import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 56628540137479) (lf 7084387479601361141788) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291179273090748661770) (lf 1062954527768805432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 801730900605157412) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 95668450738220) (lf 11476885643) (lf 11476885643)) (node (lf 16174817455) (lf 1117005965339246636) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158293) (lf 909817289648668680) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 945849387216158762) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 7084252365015470014480) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1135009369000935482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 129749620686856) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 909834883848290372) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 5637505048) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 860278797688422412) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 909804097522712588) (lf 1925227) (lf 1925227)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438613270539) (lf 1080949679992700956) (lf 32438613270539) (lf 32438613270539)) (node (lf 59928551710733) (lf 115461539561554) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798484) (lf 8707745998485074772004) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 702640716170477700) (lf 837765199141748782) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308986035) (lf 8855274920576303972398) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415303) (lf 93465468026888) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 846777891995222072) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 783705505637187600) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 9298239982621621616704) (lf 1581241) (lf 1581241)) (node (lf 106994141370981130044981282) (lf 7305649320498383061004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 8117513257211776352326) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 864793387331960856) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 860278798225293332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 100060658843692) (lf 33538124898341) (lf 33538124898341)) (node (lf 130855776895174) (lf 738667307118723080) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130775) (lf 1098968476817358884) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 981886984287633466) (lf 13892706443) (lf 13892706443)) (node (lf 16443187365) (lf 9297996782744185028662) (lf 16443187365) (lf 16443187365)) (node (lf 66526426865689) (lf 909830483788398600) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067180253) (lf 972878681561825336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 9298023783451228373008) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 9298239990318203011150) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 765688909446594572) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 990910672257384536) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 138546787221528) (lf 2214830105) (lf 2214830105)) (node (lf 15302435010) (lf 860280998456541222) (lf 15302435010) (lf 15302435010)) (node (lf 138554371817700) (lf 828743702276407316) (lf 138554371817700) (lf 138554371817700)) (lf 3277117))) (node (node (node (lf 9739988966106397196292) (lf 10939105304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 927847081589604396) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 801722100888010760) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 6936777505910978658346) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422773267) (lf 138549404860500) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 8855419040162426601526) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241098) (lf 1098987168514752520) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513899808129212) (lf 8117477222917199183932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 9298275985030361579536) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 129755190755423) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 8117414146134136815628) (lf 1892455) (lf 1892455)) (lf 3277083)) (node (node (lf 417827) (lf 864776894657429532) (lf 417827) (lf 417827)) (node (lf 860231) (lf 882810541734133802) (lf 860231) (lf 860231)) (node (lf 16040714415) (lf 8707836061681529323540) (lf 16040714415) (lf 16040714415)) (lf 3293523)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 8855274910680699322396) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212802) (lf 909834889686761540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 8707691955289546227748) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740152582155) (lf 105564055535660) (lf 24740152582155) (lf 24740152582155)) (node (lf 131954281660560) (lf 136347495596076) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 90166933094408) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 1062942977796407338) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 105558754033728) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248788697) (lf 6272559594774731063308) (lf 17248788697) (lf 17248788697)) (node (lf 1958079) (lf 8707809066472044118084) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 136347495268376) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 860288693293219852) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 9002956940865608237068) (lf 7315742763) (lf 7315742763)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1080949679992766492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315628109) (lf 990910678095855704) (lf 7315628109) (lf 7315628109)) (node (lf 16980582645) (lf 8707755005684329529380) (lf 16980582645) (lf 16980582645))) (node (node (lf 85771370446980) (lf 927837191689322542) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416606357) (lf 9150449847353957941294) (lf 12416606357) (lf 12416606357)) (node (lf 1108004270019068054) (lf 909824986230177800) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366077) (lf 7453367412465659838520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338296188949) (lf 8855256889685120040976) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 1117005965339246668) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 8707601870102859120652) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 990900776652734534) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614215221262) (lf 105558217064472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 882810540257738772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792233005) (lf 8707601874500905631764) (lf 68726792233005) (lf 68726792233005)) (lf 3326259))) (node (node (node (lf 2617319431) (lf 10939293740) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 1080963973643681836) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071970524325265550) (lf 846753699786227720) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781975) (lf 6936741474914936373286) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 927847087293972544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220117) (lf 8043645207327418089526) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 891820483057057800) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1062950674377801784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85232590957988797898440714) (lf 981863889644388368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 1117024657037197396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 7969795157547918180364) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 1062970465587101788) (lf 3326221) (lf 3326221))) (node (node (lf 4362346521) (lf 117653516222488) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 860290894061338662) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991)) (lf 3440961))) (node (node (node (lf 2885787659) (lf 89620667007004) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1080969471201902636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 891794094777597960) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955257345633878072) (lf 8707691958588081111082) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013707411) (lf 702640708586242064) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9298239977124063477814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1098989367538040840) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 8707836083671761879100) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 864776894657298456) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767532) (lf 105015977410568) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7047274535) (lf 7453367388276404027404) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 1466531) (lf 963856087935975452) (lf 1466531) (lf 1466531)) (node (lf 729157) (lf 1098983323848310826) (lf 729157) (lf 729157)) (node (lf 70926084186217) (lf 1098959680724336660) (lf 70926084186217) (lf 70926084186217)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 7600923335263932383260) (lf 15503646887) (lf 15503646887)) (node (lf 5167996997) (lf 1062957277017636932) (lf 5167996997) (lf 5167996997)) (node (lf 16846315699) (lf 846766896878944292) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217707533) (lf 10939433004) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289668611578869858322) (lf 1080983764853276716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762089264516544363790356) (lf 91266444738568) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980598971) (lf 882803390479368242) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 79169937834000) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908952) (lf 8855365002464456196160) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14765719712) (lf 8117234002149041668108) (lf 14765719712) (lf 14765719712)) (node (lf 8658067569) (lf 9002983993249698086980) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 1116988373152940056) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 891817738975625228) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 990868890815528972) (lf 15906726091) (lf 15906726091)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 9298275991627431346204) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 1098997069152944216) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 8707809048879858073636) (lf 2023543) (lf 2023543))) (node (node (lf 3154239499) (lf 1116988376039227438) (lf 3154239499) (lf 3154239499)) (node (lf 16443220147) (lf 9150666020136072118318) (lf 16443220147) (lf 16443220147)) (node (lf 5973401685) (lf 882806686598234120) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 8707746009480191049784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846089) (lf 837748701165731856) (lf 48932092846089) (lf 48932092846089)) (node (lf 67623924949035) (lf 136347495596108) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 7969741114352389636108) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 972888577166475338) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 1116998268757737496) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 990896931314827284) (lf 680003) (lf 680003)) (node (lf 110016824868412175078228012) (lf 747678908983590932) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3178809))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 102259682132012) (lf 59926403915789) (lf 59926403915789)) (node (lf 925775) (lf 945832893064773640) (lf 925775) (lf 925775)) (node (lf 2039929) (lf 8707745999584586399782) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 1135012670153392192) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675520901268) (lf 1080963973643862070) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825608357357895706) (lf 107759119400968) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224522429) (lf 7453367414664683094076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 927820693713305616) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 105012756471820) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 7453313345080875483148) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 1319069) (lf 1080983764853276696) (lf 1319069) (lf 1319069)) (node (lf 1035945575865442498) (lf 972882534013272102) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 9002893894868871446548) (lf 16175194347) (lf 16175194347)) (lf 3547567))) (node (node (node (lf 5033517067) (lf 864780749122306076) (lf 5033517067) (lf 5033517067)) (node (lf 11745419407) (lf 5637767212) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 81370839941128) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641107641) (lf 8707709972986590625834) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 79169937670160) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 864793388674187322) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 1098993765584617480) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 1062952873401057340) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 1116978477548142616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 108858027065352) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 882782499758440460) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 10773348923200854310916) (lf 7084333436405832597532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973254153) (lf 990896933328093234) (lf 5973254153) (lf 5973254153)) (node (lf 16175194349) (lf 7231889378995314442276) (lf 16175194349) (lf 16175194349)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 9298023790048298139676) (lf 1515685) (lf 1515685)) (node (lf 51132458688581) (lf 972888583004946506) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528306159701) (lf 7748515306650433257508) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 81000834017453136196747268) (lf 136350381572140) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550856883) (lf 819750794793762862) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215052822) (lf 882798990016725000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 972875383026942002) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1116971880478507024) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1116998268757901376) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 6272631652368769122316) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1062957271447568452) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 100061195714584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 990896930777956364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 1098955282677825548) (lf 16846250187) (lf 16846250187)) (lf 3408175))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 1080959575597105196) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214671) (lf 129755190755432) (lf 5302214671) (lf 5302214671)) (node (lf 8121147447) (lf 9002983975657512042532) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 864793393975787578) (lf 9731956871) (lf 9731956871)) (node (lf 12685090981) (lf 837769591349788726) (lf 12685090981) (lf 12685090981)) (node (lf 5973401625) (lf 1062950674377408520) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 8707773031077955321912) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 864770298393133072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 1135039055815114828) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 6936741460621285212172) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 990907373722501202) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 117653516156952) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 860278799299035172) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 7969759133148945661972) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391803))) (node (node (node (lf 891803995751956615) (lf 89619861962768) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11068532865973856059404) (lf 1080966172666970156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 630801) (lf 1062926485121237000) (lf 630801) (lf 630801)) (node (lf 66528306077785) (lf 8707836071577133973542) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1812111379) (lf 119857706909780) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9298086854736732602422) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 972886377069330440) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 882808888037507132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 1116971880478834704) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 107764958093380) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547845) (lf 9002839847275296391180) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 1335331) (lf 1135043453861691416) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1098983323579875366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 945837292588253204) (lf 16040943823) (lf 16040943823)) (lf 3342661))) (node (node (node (lf 11476770955) (lf 89620667334684) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 136347495530540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 828752495148040200) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812229816) (lf 9002893906963499352106) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 1134986279256260624) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 102260219150394) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 1098997064119549960) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 8707755023276515573828) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 102258474057752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 12818645000) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365720617126) (lf 891789699013197836) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178789)) (node (node (lf 1876133) (lf 819740899189112860) (lf 1876133) (lf 1876133)) (node (lf 860169) (lf 882810542673657912) (lf 860169) (lf 860169)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 837755297698627612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233316286277107722) (lf 882810542942093372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 6936804524210208047140) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 100066497314860) (lf 13624369291) (lf 13624369291)) (node (lf 1581201) (lf 117653516222508) (lf 1581201) (lf 1581201)) (node (lf 48933972254741) (lf 945846087204503560) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 972870984980430890) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 702640711807500304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 9150566947541339553850) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 134148204068872) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 8707773037675025088580) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 117653515894808) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 860280996711710732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449976939) (lf 8707773006888699510796) (lf 7449976939) (lf 7449976939)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1116978477548535836) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241755205) (lf 115455701016658) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028083) (lf 9002893903664964468772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 864786796906020910) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 9150422825756193669166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 1062942977795899400) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 8707709980683172020280) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 963870385950048390) (lf 9150368766067990708240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 9298276011418640646208) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 7748371178268217606156) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 945864780378947654) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 102259682131992) (lf 221199) (lf 221199)) (node (lf 12953559225) (lf 860280997248581652) (lf 12953559225) (lf 12953559225)) (node (lf 68727060930637) (lf 7748371182666264117268) (lf 68727060930637) (lf 68727060930637)) (lf 3195187))) (node (node (node (lf 882795696851353733) (lf 3506559) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 24741897609229) (lf 927841584031383596) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813011087502) (lf 765688905285599240) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130743) (lf 9003074047650059616292) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 1080966176089964602) (lf 11745222791) (lf 11745222791)) (node (lf 16443187349) (lf 864791189114060854) (lf 16443187349) (lf 16443187349)) (node (lf 8120901657) (lf 972880879511109640) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 990893080071340088) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107144219) (lf 927820693310636048) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 1080981565829988436) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 8707628891700623392780) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1062968266563846232) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 1080977167783411736) (lf 2214830097) (lf 2214830097)) (node (lf 13222035588) (lf 765703202493775910) (lf 13222035588) (lf 13222035588)) (node (lf 138554573168868) (lf 846758100785922068) (lf 138554573168868) (lf 138554573168868)) (lf 3350935))) (node (node (node (lf 1138699) (lf 95668450738200) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 105558753935404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 828743699054886920) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950812216) (lf 6936804527508742930474) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 1135026963804553306) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820241050) (lf 945866977925742600) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9335178535360133824700) (lf 909830485801779260) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025429) (lf 85764859985944) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 105013292728328) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 846753702739410956) (lf 7449944167) (lf 7449944167)) (lf 3375389)) (node (node (lf 1351843) (lf 85767007600668) (lf 1351843) (lf 1351843)) (node (lf 581641) (lf 972882534281707562) (lf 581641) (lf 581641)) (node (lf 8855513644349823500462) (lf 990873288862040084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 9150422815860589019164) (lf 11745419399) (lf 11745419399)) (node (lf 981897982089117834) (lf 990899682979577924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 9002839860469435924516) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143932939) (lf 105557613084716) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 138546787287084) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1062939679260966920) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 1098971775352242218) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 1080969471202000960) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832836769) (lf 7231790286609372577804) (lf 14832836769) (lf 14832836769)) (node (lf 1153058960071049406) (lf 9002956971651933814852) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914386137229) (lf 138546786959384) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 860290892316508172) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 972854492306014220) (lf 7181262891) (lf 7181262891)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 1134992876326518812) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241755149) (lf 118760074444888) (lf 6241755149) (lf 6241755149)) (node (lf 16712114405) (lf 8117477209723059650596) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771571798148) (lf 95668451049518) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443187379) (lf 9298023799943902789678) (lf 16443187379) (lf 16443187379)) (node (lf 1108004270018969750) (lf 97863514603528) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329235005) (lf 7748515317645549535288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759285257) (lf 9150404794865009737744) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1135020364117164108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (node (lf 2105537) (lf 1062958370959196230) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 927847081589604376) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 909832138022010900) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630956) (lf 9002749779680795328532) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 89619861536784) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 1116992771199516716) (lf 59926403964941) (lf 59926403964941)) (node (lf 647245) (lf 882782497342062600) (lf 647245) (lf 647245)) (node (lf 16577781943) (lf 6936804525309719674918) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 105564055699520) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 8855301946572114755638) (lf 16443023509) (lf 16443023509)) (node (lf 51133398278219) (lf 945863679390810120) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 1098979471933636664) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 1080943082922934288) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 1135039055815114836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 801717706465624076) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1098999263142936668) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 131948912214040) (lf 4362346513) (lf 4362346513)) (node (lf 5839052807) (lf 882810541465698342) (lf 5839052807) (lf 5839052807)) (node (lf 7449960495) (lf 8117450179329202356244) (lf 7449960495) (lf 7449960495)) (lf 3473729))) (node (node (node (lf 5033271307) (lf 85766403620892) (lf 5033271307) (lf 5033271307)) (node (lf 11745452199) (lf 1116998268757737516) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 909808493555515400) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 7231970447087142141994) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161191059) (lf 79167790186512) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9298276005921082507318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 990907372917112840) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 9002983988851651575868) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 85767007469592) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 107764957872136) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7986798631) (lf 7748515293456293724172) (lf 7986798631) (lf 7986798631)) (lf 3490077)) (node (node (lf 1351717) (lf 1080949679992438812) (lf 1351717) (lf 1351717)) (node (lf 860229) (lf 882810542271004722) (lf 860229) (lf 860229)) (node (lf 7584194665) (lf 747687705076613156) (lf 7584194665) (lf 7584194665)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 864776895999770652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755211) (lf 1098986074036666436) (lf 6241755211) (lf 6241755211)) (node (lf 16309182643) (lf 8707709969688055742500) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217805837) (lf 117658683621420) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920815357227327522) (lf 1117024657037197356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1761367) (lf 1062940778772611080) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8707746006181656166450) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 927820693310373904) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058732695576) (lf 9150512907644345892928) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 140752254075040) (lf 666609717644263436) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658067521) (lf 990899677141106756) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 837769590141796376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 909832137485139980) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 8707854071681992327180) (lf 15906726059) (lf 15906726059)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 837765192095219756) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 120959097700444) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147507) (lf 9002956954059747770404) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 1135002774548742190) (lf 3154239495) (lf 3154239495)) (node (lf 12013838485) (lf 9298239972726016966702) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882133) (lf 891813885987192840) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658288700) (lf 9002893914660080746552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 8855274904083629555728) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 138546787287116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 8707610877302113878028) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 8707836091368343273546) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 105013293416468) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623227781164) (lf 9002758786880050085908) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3211577))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 927843783054671916) (lf 59927477723149) (lf 59927477723149)) (node (lf 647185) (lf 972854491231649800) (lf 647185) (lf 647185)) (node (lf 66528440393833) (lf 9002893904764476096550) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956877) (lf 5637767203) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476094877844) (lf 1116992771199696950) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104576584825607806998102042) (lf 1062957271447273480) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527069) (lf 7748515319844572790844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 105013293342740) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 7969822179145682452492) (lf 16443613413) (lf 16443613413)) (lf 3293461)) (node (node (lf 12953329809) (lf 1135026961187029016) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 990896932522786854) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 891794097059708948) (lf 16175194343) (lf 16175194343)) (lf 3178821))) (node (node (node (lf 80396297311661228071944203) (lf 85767007526940) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16040452263) (lf 117653516156972) (lf 16040452263) (lf 16040452263)) (node (lf 64327403610195) (lf 1062930883167813640) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956054201) (lf 7305793452179133595690) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 927820693310210064) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8855301948771138011194) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 990910671452045320) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 1098981670956892220) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 1134992876326060056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 115455096930312) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781959) (lf 8707745985290935238668) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 1315106069256880132) (lf 783712102170083356) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7046995977) (lf 105015306682418) (lf 7046995977) (lf 7046995977)) (node (lf 17248952557) (lf 7305676355290286866468) (lf 17248952557) (lf 17248952557)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (node (lf 12349391012) (lf 927827290380402716) (lf 12349391012) (lf 12349391012)) (node (lf 59928551710789) (lf 1062960575552520266) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 7969876235535350530084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017453136398098436) (lf 136352529055788) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282388627) (lf 819750795330633774) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 891806189405683720) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 1062947375842918450) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1134986279256424464) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 1135012667535818816) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 6789140486433576091660) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 1098986069003403332) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 981884780365135896) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 105012756545548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250155) (lf 9003074034455920082956) (lf 16846250155) (lf 16846250155)) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 1135002771930857516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 134153237332072) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 990882084955062308) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 102265520750650) (lf 11745239183) (lf 11745239183)) (node (lf 12685090965) (lf 837769591886659638) (lf 12685090965) (lf 12685090965)) (node (lf 66526426882073) (lf 1098979471933243400) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245805) (lf 8117513249515194957880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107194376) (lf 7600923328666862616592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 1135043453861691468) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 7231889365801174908940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 9003002015344788996178) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 119852807847960) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 882810541331480612) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 8707628896098669903892) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473723))) (node (node (node (lf 1677795335) (lf 963859940119330832) (lf 1677795335) (lf 1677795335)) (node (lf 11068532865973856010252) (lf 1116994970222805036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583932433) (lf 1098955282677071880) (lf 7583932433) (lf 7583932433)) (node (lf 66528306077753) (lf 1062940778773151782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 131948912214051) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 1080963973643927606) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 990900775847247880) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131228) (lf 8707746011679214305340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 1134986279256752144) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 118760074371160) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 7231970430594467725324) (lf 16443547813) (lf 16443547813)) (lf 3490073)) (node (node (lf 303139) (lf 783712100156801052) (lf 303139) (lf 303139)) (node (lf 581701) (lf 801734198536060970) (lf 581701) (lf 581701)) (node (lf 16040943791) (lf 8707809040083765051412) (lf 16040943791) (lf 16040943791)) (lf 3162443))) (node (node (node (lf 13624254603) (lf 1080953531236483100) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 138546787221548) (lf 1581231) (lf 1581231)) (node (lf 51132995624981) (lf 846766893925957640) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521802424) (lf 891806191687614506) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944596496403) (lf 702640709660016656) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 981886979388637242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 120953259130888) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 9002902928456405270596) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 105557411594264) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 6980100104) (lf 12953559197) (lf 12953559197)) (node (lf 8121032805) (lf 8707754992490189996044) (lf 8121032805) (lf 8121032805)) (lf 3195173)) (node (node (lf 1368103) (lf 8855256896282189807644) (lf 1368103) (lf 1368103)) (node (lf 7047159817) (lf 972882535221231672) (lf 7047159817) (lf 7047159817)) (node (lf 7852679219) (lf 765702103586127908) (lf 7852679219) (lf 7852679219)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 10847144907794593103878) (lf 7600896313666168111132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 972882535489667132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 7969822192339821985828) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 102265520603180) (lf 13624500363) (lf 13624500363)) (node (lf 1974465) (lf 119852807913516) (lf 1974465) (lf 1974465)) (node (lf 64327403610133) (lf 972867685371379720) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 8707836073776157229098) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 7600761199080276983824) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 9298239979323086733370) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1099008059235991560) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8117513256112264724548) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 119852807585816) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 765688908842614796) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 8117513225325939146764) (lf 8255283307) (lf 8255283307)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 1134992876326453276) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315497029) (lf 1062964973599031378) (lf 7315497029) (lf 7315497029)) (node (lf 16712114419) (lf 7748524313849688014884) (lf 16712114419) (lf 16712114419))) (node (node (lf 79174300680324) (lf 864786790463569966) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685090995) (lf 864786791067549742) (lf 12685090995) (lf 12685090995)) (node (lf 135804116066455) (lf 882803388063301640) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889492541) (lf 9002857885863061717048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 113255335444556) (lf 2039993) (lf 2039993)) (node (lf 1925349) (lf 7969732107153134878732) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 8707809067571555745862) (lf 2105593) (lf 2105593))) (node (node (lf 188431) (lf 1116994970222805016) (lf 188431) (lf 188431)) (node (lf 12953559201) (lf 860285395295158292) (lf 12953559201) (lf 12953559201)) (node (lf 68727060930605) (lf 7969732111551181389844) (lf 68727060930605) (lf 68727060930605)) (lf 3277107))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 100061195714604) (lf 59926403964965) (lf 59926403964965)) (node (lf 130855776895118) (lf 801717702841434120) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577880279) (lf 6567806593440074252326) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1116994973108994106) (lf 13892706439) (lf 13892706439)) (node (lf 12684927125) (lf 7600923349557583544374) (lf 12684927125) (lf 12684927125)) (node (lf 16711885015) (lf 103361072824328) (lf 16711885015) (lf 16711885015)) (node (lf 139105067049149) (lf 8707854095871248138296) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959644179) (lf 79170474967056) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 1117010363385823316) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 9002776796880513089548) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 1098997064119681112) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 1117005965339246616) (lf 4362346525) (lf 4362346525)) (node (lf 125357547602052) (lf 860285396503117862) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 9002857866071852417044) (lf 1957999) (lf 1957999)) (lf 3375425))) (node (node (node (lf 1006739467) (lf 102265520603160) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 963875879145439276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 846758097832804360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643491687329514818043960) (lf 7231952432688632627242) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659219) (lf 1135039058432458864) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 9298140897932261146678) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820175514) (lf 111057654333448) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872510601273245884) (lf 9002956967253887303740) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 33537319477269) (lf 819740897712504856) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570745373) (lf 105014366601224) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 8707709956493916209164) (lf 7986815079) (lf 7986815079)) (lf 3391773)) (node (node (lf 1368227) (lf 927827290380140572) (lf 1368227) (lf 1368227)) (node (lf 5973270537) (lf 990896932791222314) (lf 5973270537) (lf 5973270537)) (node (lf 1974385) (lf 9003001981259928535060) (lf 1974385) (lf 1974385)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 9297996768450533867548) (lf 15503581351) (lf 15503581351)) (node (lf 1053955576127045770) (lf 107764958167108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 7231970443788607258660) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 10939367468) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284424723) (lf 1080981565829988396) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 1098968476816801800) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 9003074050948594499626) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 819734300642869264) (lf 1677910035) (lf 1677910035)) (node (lf 1405158271937331224) (lf 1116998268757835840) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17248755873) (lf 7748299120674179547148) (lf 17248755873) (lf 17248755873)) (node (lf 2105473) (lf 972885278631592004) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 864786790262095896) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 846753702135431180) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 8707836057283482812428) (lf 16040960235) (lf 16040960235)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 9150666010240467468316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315496973) (lf 118754235899992) (lf 7315496973) (lf 7315496973)) (node (lf 16980549861) (lf 8707773020082839044132) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 963865988708352046) (lf 1171471) (lf 1171471)) (node (lf 12685041829) (lf 95663149383726) (lf 12685041829) (lf 12685041829)) (node (lf 1108003719927611542) (lf 1062947375842476040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68726792364093) (lf 8117450199120411656248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945329673) (lf 9297978747454954586128) (lf 48929945329673) (lf 48929945329673)) (node (lf 67624059232307) (lf 117653516222540) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 6272640659568023879692) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1098987168515031110) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 981890277923356696) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 945860935041040404) (lf 581699) (lf 581699)) (node (lf 110016382146554406048989228) (lf 7231871355800711905300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 1135007169977434156) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583948877) (lf 891789696731021320) (lf 7583948877) (lf 7583948877)) (node (lf 16577650871) (lf 7748515307749944885286) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973581) (lf 981890282822516800) (lf 1140973581) (lf 1140973581)) (node (lf 846777896962130068) (lf 9298023804341949300790) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825608357357961290) (lf 972885277557686280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224653533) (lf 9003074058645175894072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 1116971880478769168) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 9298276025712291807322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 8707664920497642422284) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 1099008059235991656) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 136347495596056) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 909832139229970470) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 882786897804951572) (lf 7449927727) (lf 7449927727)) (lf 3506497))) (node (node (node (lf 5033287691) (lf 783715955829489692) (lf 5033287691) (lf 5033287691)) (node (lf 11745452175) (lf 1135012667535654956) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 945837291111350280) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775325369) (lf 7969840210036866383914) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 864793388137316410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 115455700910088) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 990895279094595644) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 981870486713761816) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 107758515421192) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 6912794663) (lf 7969876222341210996748) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 1315075282931302404) (lf 1116978477548273692) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 565257) (lf 909832140035276850) (lf 565257) (lf 565257)) (node (lf 8657969261) (lf 6789167521225479897124) (lf 8657969261) (lf 8657969261)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 1368229) (lf 8855301932278463594524) (lf 1368229) (lf 1368229)) (node (lf 7315497035) (lf 108864469794886) (lf 7315497035) (lf 7315497035)) (node (lf 9224480056519836713138) (lf 7305793448880598712356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017446539126980612) (lf 119857706909740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920813158002606098) (lf 1135039055815114796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106587207) (lf 828755793682972680) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 891810589734125618) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175943) (lf 79170474704912) (lf 3691175943) (lf 3691175943)) (node (lf 12953526455) (lf 9298086860234290741312) (lf 12953526455) (lf 12953526455)) (node (lf 17181671584) (lf 8707529812508821061644) (lf 17181671584) (lf 17181671584)) (node (lf 8658034801) (lf 8707854102468317904964) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 100060658843672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 945860934504169484) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 9003001976861882023948) (lf 16040943819) (lf 16040943819)) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715851) (lf 864786790262095916) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468941) (lf 1062970471157170268) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147495) (lf 972867686445547556) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 9298276001523035996206) (lf 16443138213) (lf 16443138213)) (node (lf 48934106603545) (lf 972878680487821320) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 891813888269008952) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 9150422809263519252496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 1117010363385823308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 6567806579146423091212) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 1062960569982451786) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 113254932774936) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1062954525352886292) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 6789167512429386874900) (lf 139104396091627) (lf 139104396091627)) (lf 3277113))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 102260219002924) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7583948817) (lf 990868890009567240) (lf 7583948817) (lf 7583948817)) (node (lf 66528440295481) (lf 9002956955159259398182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805715085) (lf 10939433036) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675118133396) (lf 1135007169977614390) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510733439179) (lf 1098986069003108360) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527037) (lf 7969876248729490063420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 9150512881256066826256) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 105014501302310) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 828739304229896204) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 1319057) (lf 1117024657037197336) (lf 1319057) (lf 1319057)) (node (lf 1035941177349128326) (lf 105014501376038) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 909808495569223700) (lf 16175194319) (lf 16175194319)) (lf 3260741))) (node (node (node (lf 9597722763) (lf 89620667269148) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 119852807847980) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 1098959680723648520) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 882798992432857130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161436819) (lf 1080943082922508304) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 9150449853951027707962) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556749) (lf 118754235842568) (lf 68725718556749) (lf 68725718556749)) (node (lf 115457138689183988937637950) (lf 8117459212916736180292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 95660598984728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 118760074313736) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 10773348923200854310916) (lf 8855220867485170778140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 860249) (lf 1062954527366152242) (lf 860249) (lf 860249)) (node (lf 140753663541484) (lf 7748398213060121411620) (lf 140753663541484) (lf 140753663541484)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 85767544733724) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 972892981051457618) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 8117450188125295378468) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720907) (lf 138549404860460) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308953267) (lf 9297978763947629002798) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 909820588183601160) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 1098976173398753330) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 6862972500923845558288) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 8855419045659984740416) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 6936714439023520940044) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 9003074065242245660740) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 1080963973643681816) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1062954524816015372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 6272631656766815633428) (lf 15772246187) (lf 15772246187)) (lf 3506479))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 837769590141796396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 1099008064269221996) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 8707854084876131860516) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 102265520816186) (lf 13892722831) (lf 13892722831)) (node (lf 16443220153) (lf 8855274924974350483510) (lf 16443220153) (lf 16443220153)) (node (lf 8120901717) (lf 882808885621522440) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245789) (lf 945857083797553208) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 8855301925681393827856) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1080977167783460942) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 7305676342096147333132) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1062964968028962898) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 131948912148504) (lf 1564815) (lf 1564815)) (node (lf 5704884293) (lf 972882533879054372) (lf 5704884293) (lf 5704884293)) (node (lf 131957302051044) (lf 801722104512135188) (lf 131957302051044) (lf 131957302051044)) (lf 3506491))) (node (node (node (lf 1677795333) (lf 1080953530431176720) (lf 1677795333) (lf 1677795333)) (node (lf 1433647) (lf 1135009369000722476) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 738671705165299720) (lf 925713) (lf 925713)) (node (lf 66528305946681) (lf 1098969576328986662) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570207763) (lf 131952334995540) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 1116992771199762486) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 108858631045128) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 9002893916859104002108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 9150666003643397701648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 120959097626716) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369543845) (lf 7453331359479384997900) (lf 15369543845) (lf 15369543845)) (lf 3522841)) (node (node (lf 319523) (lf 819740897712635932) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 828755796300333098) (lf 7047012421) (lf 7047012421)) (node (lf 16040911055) (lf 9002956945263654748180) (lf 16040911055) (lf 16040911055)) (lf 3293515))) (node (node (node (lf 11476787339) (lf 1116982328255512604) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 113255335444524) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 882795691481792520) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315055288) (lf 8707755008982864412714) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1080966172667183162) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1062970465587003400) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 7748542345840383574084) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 5100634136) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123837) (lf 129755190755336) (lf 16980123837) (lf 16980123837)) (node (lf 8121098345) (lf 7969903243938975268876) (lf 8121098345) (lf 8121098345)) (lf 3227941)) (node (node (lf 30239724199943) (lf 9150404801462079504412) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 990896933730746424) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 8707628904894762926116) (lf 7986896947) (lf 7986896947)) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 837755298235498524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 105015977771068) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 828752498369429540) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 102259078152236) (lf 1155085) (lf 1155085)) (node (lf 1974417) (lf 131948912214060) (lf 1974417) (lf 1974417)) (node (lf 64327672045637) (lf 990882084149297160) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 8707854088174666743850) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312389) (lf 702640712344371216) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 927847081589702720) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 6051198665889813790732) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 945863680867319876) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 131948911886360) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 860285394758287372) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 945832894541742092) (lf 7315742795) (lf 7315742795)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 8855364982673246896156) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 1098993770618060882) (lf 5167947789) (lf 5167947789)) (node (lf 16980549875) (lf 891802893152731172) (lf 16980549875) (lf 16980549875))) (node (node (lf 85771571798154) (lf 95668450983982) (lf 85771571798154) (lf 85771571798154)) (node (lf 12416606373) (lf 864786791604420654) (lf 12416606373) (lf 12416606373)) (node (lf 1108004270019068102) (lf 891810587452260360) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329366109) (lf 7305793459875714990136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143619751945) (lf 7084369458605781860368) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 1080977167783411788) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 738667311682322444) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 972886378143219782) (lf 17249018049) (lf 17249018049))) (node (node (lf 516111) (lf 1135009369000722456) (lf 516111) (lf 516111)) (node (lf 17248559293) (lf 860288693830090772) (lf 17248559293) (lf 17248559293)) (node (lf 62129722466349) (lf 738671709728833556) (lf 62129722466349) (lf 62129722466349)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 89619861889040) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 981884780365135916) (lf 33538124898317) (lf 33538124898317)) (node (lf 130855776862350) (lf 828739301008310280) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880247) (lf 6789167522324991524902) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 1135009371618508858) (lf 13892968591) (lf 13892968591)) (node (lf 16443220133) (lf 864791189650931766) (lf 16443220133) (lf 16443220133)) (node (lf 16644776150) (lf 1062952873400696840) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719085) (lf 9003002001051137835064) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 963849490866470928) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1080983764853276756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 6936777489418304241676) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 9003074076237361938520) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 1135020364117164056) (lf 2214797329) (lf 2214797329)) (node (lf 125357547602052) (lf 860288695038050342) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211023) (lf 7305793440084505690132) (lf 7584211023) (lf 7584211023)) (lf 3408193))) (node (node (node (lf 1812045835) (lf 138549404860440) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 981890277923356716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 882786895388639240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445145505848) (lf 7969822195638356869162) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 1135043456478969976) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126020317460381850) (lf 1062960569982205960) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056891) (lf 972880880585080892) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 837755296490422296) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499585654812) (lf 105014500835336) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047274567) (lf 7305793435686459179020) (lf 7047274567) (lf 7047274567)) (lf 3440925)) (node (node (lf 1400995) (lf 85767544471580) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 105014769811498) (lf 7047012361) (lf 7047012361)) (node (lf 7584211053) (lf 1062930883168501780) (lf 7584211053) (lf 7584211053)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 864776895462899740) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173196812426) (lf 107759119622212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 7969840206738331500580) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 5100822572) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878470707) (lf 1135024762163740716) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632900) (lf 882796790993436680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599003) (lf 6936804531906789441586) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910023) (lf 864770297587662864) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058732695606) (lf 1135012667535753280) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17181671640) (lf 7969660049559096819724) (lf 17181671640) (lf 17181671640)) (node (lf 8658067577) (lf 8707836088069808390212) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 95662612267032) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 882810539720867852) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 9002983962463372509196) (lf 16846266603) (lf 16846266603)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 9298239962830412316700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468997) (lf 1062968272133914712) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135043461982863588) (lf 945846088681275428) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 12685041813) (lf 1080959575597416494) (lf 12685041813) (lf 12685041813)) (node (lf 1777753) (lf 846777889042399240) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 882806689014251576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 837748700628860944) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 131948912214092) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 6936723446222775697420) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 945866979402203210) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 1080969471201902616) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 972882532805312532) (lf 614467) (lf 614467)) (node (lf 110016824881924623630434348) (lf 7748380189865518874644) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 89619861700624) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 864793387331960876) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231057) (lf 909804095508938760) (lf 5302231057) (lf 5302231057)) (node (lf 9150697582724241866934) (lf 882796793409601574) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140957193) (lf 1080969474624847936) (lf 1140957193) (lf 1140957193)) (node (lf 1098981675520901284) (lf 100061195894838) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357961242) (lf 990899676335603720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 7305793462074738245692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 1134986279256686608) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 9298276037806919712880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 6936804511016068513804) (lf 7852564517) (lf 7852564517)) (lf 3178773)) (node (node (lf 12953329821) (lf 1117010363385823256) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 945860936248999974) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 8707745989688981749780) (lf 7449731119) (lf 7449731119)) (lf 3522881))) (node (node (node (lf 2885902347) (lf 837759151358033948) (lf 2885902347) (lf 2885902347)) (node (lf 16040452267) (lf 113254932774956) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 990873288056143880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 846770195413827626) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 864770297587499024) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 7600923351756606799930) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1062964968028782600) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 8707854098070271393852) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 1080949679992307736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 108864469516296) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 8117450174931155845132) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 1315106069726666786) (lf 1134992876326191132) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7047159877) (lf 972882534818578482) (lf 7047159877) (lf 7047159877)) (node (lf 13577380161132323242088) (lf 6936741473815424745508) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 9150449837458353291292) (lf 1515687) (lf 1515687)) (node (lf 5167996941) (lf 108858631249990) (lf 5167996941) (lf 5167996941)) (node (lf 2007157) (lf 7453367401470543560740) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098442) (lf 131952334995500) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11289920815357025861650) (lf 1135043453861691436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215151126) (lf 846770192460890120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 8707809056576439468082) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1080943082922672144) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 1080969471202066496) (lf 1515703) (lf 1515703)) (node (lf 17181638816) (lf 9002677717688710758412) (lf 17181638816) (lf 17181638816)) (node (lf 8658034753) (lf 9003002007648207601732) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939732) (lf 927841584031383576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 972882532268441612) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 1062926485121990668) (lf 16040943787) (lf 16040943787)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 95662612267052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1098999268176199772) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8707836070477622345764) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1135007172595253302) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 8120901719) (lf 101162049536008) (lf 8120901719) (lf 8120901719)) (node (lf 114852565098911132447113276) (lf 8117477220718175928376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252196339615170568) (lf 9297996761853464100880) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 1117024657037197388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 6789167508031340363788) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1098989367538286666) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 5637767192) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 7231889370199221420052) (lf 139104396091621) (lf 139104396091621)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 981886979388424236) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925773) (lf 76972793364488) (lf 925773) (lf 925773)) (node (lf 70926621122665) (lf 972868785957175334) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 87970662170764) (lf 131952334995532) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098981675520786580) (lf 9150512902146787754038) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 138003542139091) (lf 945864778902454280) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 8117450201319434911804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 1080943082922999824) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 105014769737770) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901)) (lf 3375385)) (node (node (lf 1581217) (lf 1135039055815114776) (lf 1581217) (lf 1581217)) (node (lf 1035945575395639430) (lf 1062954526560845862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 8117513229723985657876) (lf 16175194287) (lf 16175194287)) (lf 3293509))) (node (node (node (lf 10403029131) (lf 85767007789084) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 131948912148524) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 765702099425329160) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 8707746001783609655338) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 1116971880478343184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9298023806540972556346) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 1062968266563715080) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 891820485338775620) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 100059182366744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 118753631862792) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 7748524300655548481548) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 1351813) (lf 7084369465202851627036) (lf 1351813) (lf 1351813)) (node (lf 729097) (lf 1098983324385181746) (lf 729097) (lf 729097)) (node (lf 1990771) (lf 7969759141945038684196) (lf 1990771) (lf 1990771)) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 963856087936237596) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625469003) (lf 990907379560972370) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724918087124272316500) (lf 882795693897973796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720901) (lf 819750800632234030) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550824083) (lf 837765193840148526) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 972870983906312200) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7969840217733447778360) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 783705505100316688) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 7231862344203410636812) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 909835983359918150) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 1135007169977434136) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 1098983321835044876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522863))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 864791188308672556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 666609712007053320) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 1062939679261524004) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 963872585778118714) (lf 11745222795) (lf 11745222795)) (node (lf 12416491669) (lf 9150422830154240180278) (lf 12416491669) (lf 12416491669)) (node (lf 5973385241) (lf 891816085010481160) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 9002956965054864048184) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378251) (lf 9150449830861283524624) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 9150666037728258162766) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 7969759128750899150860) (lf 7315726437) (lf 7315726437)) (node (lf 3457291) (lf 1098993765584797778) (lf 3457291) (lf 3457291))) (node (node (lf 855771900466610318) (lf 136347495530520) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115943859833552900) (lf 105014367158308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138554573168874) (lf 8707664924895688933396) (lf 138554573168874) (lf 138554573168874)) (lf 3244349))) (node (node (node (lf 1677860873) (lf 1134996725959720976) (lf 1677860873) (lf 1677860873)) (node (lf 25841409253391) (lf 105558217064492) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 765693303332175880) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 6789203553321033809962) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422740499) (lf 131948912214083) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508531) (lf 1135007169977679926) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407790235) (lf 1062958370958917640) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 891816087292264508) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 12818645087) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008066820014244) (lf 7969840193544191967244) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162395)) (node (node (lf 352291) (lf 837755296490553372) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 846770194809847850) (lf 4765294601) (lf 4765294601)) (node (lf 16040911023) (lf 972858890352525332) (lf 16040911023) (lf 16040911023)) (lf 3162451))) (node (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 1974447) (lf 981897974504865836) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 891802890870751240) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410180837560) (lf 8707773023381373927466) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182728842672787832836) (lf 6862891436130552741904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 1116994970223018042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1098999263142838280) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 8117477227315245695044) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 113254932512792) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 860268902083624972) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196226605860044900) (lf 8117477196528920117260) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260709)) (node (node (lf 56628540203047) (lf 9297978754052024352796) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829040082955) (lf 105015709335608) (lf 58829040082955) (lf 58829040082955)) (node (lf 8255332403) (lf 9002776810074652622884) (lf 8255332403) (lf 8255332403)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p25343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc39b47478fe61d1a3f0c7f30fc101ce4088072901f2044407479b90221e6a3c9c8110f251f9641187e48fd3208c3f44807906220ba3f7c8310fdd1ee641887b88f2320c43c84777907a1dda39fc83d0e7d1fb641e87ec8fcf20f43f347b7907a1eda3d5c83d0f551cee403873a8ffb201c40b47c1900e1f023dac8070f691efe40e87be8e8720743a147b390561eca3bac8290ee9052641481488e5b20a439647df90521f7a37ac8450de91fee41f86f48ff3210c37a47f790821bd23bbc83b0de914863fc85208eeb1fdc29047738ffa14823b7c7fb0a4106a63bb81a88ec31dd40d4475f8ee606a239fc76f035105263af81488e771d840a440738e7e01ca005c73b00151cde39b800a8e671ccc005472f8e5e002a396c72d001507d60ed854703e93fee01f83c4866b0e2419a433787120cda269c50509a5133e28284ce892f141c24b44998a0e1262201c3af080511961d884649feb0ecc7fa4f1787223c5a7f1c38f1fc53f961c88fe49fdb0ee47f64fd58b163f527d5c3b71f553eb61db8fac9f470edc7d14f7d87563df27c6c54b1f193e7e1c48f9e9f4b0edc7d24f5187663d4213cc39504f108de0f382368477079c11d423983ce08e21e0c3b30781102e1db840a88130edc20442fb87260bea17fc39305fd0c061c9830088d70ee4235434f87220d3a1a4c39106910d1e1c8834684270794109423d83ce08f27aec07d1eb93d860f38f6088db0ee423643d7876a0f5a17cc39305f10bf61c982fc854707a4151423f83ce08fa1ecc3b507b10f561da83d487a30ed41e843d3876a0f4a206c3b70819103e1db840e88e30ee423843a9871e0ea27acc3b71eb136be1da8dae9fb3079c7ec4f8387263e0a6d9c03f0ffd1d6641187588ee31dc40d447eb8fea1faa3d6c8230f5936b66d68db29ff31d4c40c4ff78aea19da7fac555078d39362da85b70a7505660ac85b29b5f015c2bb83d88d1707a4348868b0545030e06180bf004111be1dc846e9b5b36b46d7848d1c9936b6240847d1b593fce0a081729e0b12047824fe9891a1204783476d8fa21db279dc1470d1211842674f178d220d22772c5d30ba214ea410c82310413b766628c5702ce31c272acde51e2e11fc79d4e538df21bfc36d446f8c2611ba505cfe9142e282c1a989ec9b6736cc72a847f1ca537166e28ee508fe3b72237c0f508dd3fc64d889a506a626227f4cfe914d60d5452d4fef807216ba1a5c39106953fb607584709fd70a8c010823102ae0d322b8c5750ae21c2a14ac1e105293fa61ac835f15e93f9e1dc80eb08dd3f96348834a9fc71c841d44fe1877211ba7efc0af04d10d361c8834c9fbb0e44348834c9fb7053c0cc4fd98b3a021411e4fd78b12162c78145df8bbe176c29d4eff83be01a41174e678e52145a6dac42b084e105c77f4c95992a36d40968e668fbb0ebc2c587dd1fab077c038822e8faf1fcc3eb4fd381ba00cc2408f791fa31f6c08047538fe61d4a3aac7c30ea93f3e6758cff08fa333a7e6c42f086231627e5cfcb091611ec6784fcb99d6120467f4fc98a5614b434e4fc7817a11127e2c38f0e56075c1d44fc38e5614527e0c5c9071a02bc133480b905e20c44054fbf8e260e727dec0691f213eee2a386a90b613ee62a5858903be01a47c6822d0f121de27dac72b1f693ede096848502011e8641487a09f6b075c28b4fb3817a035a7d8cfb10a9e152c78e4fb19c42151c71142eb87160baa7d7c3b500a2031c1ec4fad80f6102a7d5c151029a102a7d4c5c30042052c0df4797907a1e5a7d3c1b1037a035a3b2c8310ec91a36346868b0a7502ae2ca85e2814f029c00780aa9f4b01ec2064f6f818e3dba7d1c07b081d3e8601c80e500413e7e344814706693e7624680db02053b062a281f28e7b20ac39e41f5849e07d265accb51d8119fe2f585aa8cf719fc37c867a996b0fe465a4f9b83e23e6628c8f9790061df27cac7e7107a1d5a7c9c6a7086a16c27c8c025085a033c04a4f8f8d4e122c3104f8d83b600bc12881f49f170cfc0df4803903a200a7c4c18702fe06fa7c3c6a90c41200640085ac8e731f5c39c8f858f0207c239ac735102e18827c1c64d02420bf27c0c5eb0b593dfe0c681089efb153401a848d077d3dee24080dd02053de62a781f48fb71dfc3a8c8070ea11d063ed88290e8105a60b4843501353dde089863702723dd63338f738eb61fd441245b38d1e138a2d7c079014114662d985190b5d039e03c826b0475039607380e5037d3dc63d0882910293dbe2f084449bf3178422446e5849237e21e1c3b307851b8e37186f70dc93db602a80209ed720a43ed47ff87663daa3c4c8290f111ec63d883108e631cc43ff47a58e6a1e921e2c3b307891f7620087dd0f191e1e41587869ed715641e347dd8e721f727b4cf691a4d1e1641487848f1720743c54f698aba35c22e1c11b023e00822dfc5c30a4a16fa7b3c11d023200827b2c15109c5069e0d381a30d0a0cdc35a8f638f6e20f4416439f870e0e7a7b0c07d04da08fa7afc08d01a13d760f28275046d3d6e0d681b303313d660a68151081d3d5e0be8185037d3afe24384771d7d3b567ab8ed507ea3b627abc3ed07d633120f8c1db03e13d5637e86f7029e0d2a7a9c04f00a606fa7a8c03d078d3d3e7a78f51004a00a46834f519e9e31740178c3e9e9f009c01680331881) (q (ReplayFast.packedGroup 6 0x435e34f8382a1ab0e441c985f70bf20a8c07a8bcea1a70e3c53150d1861226ca861c58921862f02867c8030b5542ae8658391071e293c81990aaa19726445dc824f0482432a85fc99117723e343be88030a9616ac2d686a9086642fc5ec479f963e0c2456542658b9209943cf86f493df0e441c78a4f219242aa4c8c9ef21922f0410c8bc707221bf41c98707071e2f544c88ba105960acc1628bd90cee2f145e4865b06562afc57a83051fe126464f790c9178208645e3839107260e3c8678991056a0b1c5e28bc906562d9c095899312f20c1c1b08ff10c52269a4c8cbd513de43245e08219178e0e4437e8707072a2f6433b865b16ce04ac4c88989043e2692867c9ef21922f0410c8bc707220e541c78b67025626844c6821f12f543261c88395217927be10c8bc70dfa1c1c1c789ef058a0b1c5d08bd921922f5433b865b16ce04ac4d850c997aa2e044f782c5174200b41638bd9055a2f1410c8bc70a8243242468bcb219b01042ae83c493df2e0410c8bc7072206c40db8393071e2f2486790cd05962e840c9816713ba277c4f0830706ae282c31489eea19b2f245ec8b81219e08645e386fd0e0e2f5433b865b219a2622867c253048e432a866c393071e292e53583051495432e5eb8bc120670e441ca9032a19317ec06d90c9052a1e9c3d08753102a0404185861ea1930c1c18290c782023fe430f50c580d20262861c391072a16042c3823f010a2f32860c32b0b123bfa85fcdb3179542f603c82368fb704043ed87f0a17716b485cc51b0afd42de0198101216b1f6c0f950b3872a0e3c14450b18c02038c23150af8dfa1c1c33b50ad97ae09445c050ab86562f02854c5fb0c3d425e25d90968f570e2434287768c231eac3e2460d8c221832853c6850d69429601981eca14715647a850a18e52400a84fc637096e19827b6c1bf01de3db284ec15b0d36138a7f5c0b70172008209fcfeb0741022e045813f02e9426e0a0868506693f0e0eb8fc28a270744289509983aa145a81bc365043e40da84bc1130c6e125a84ac28b2127185c16a4fa180f2079c7d04abd8afa2af2848c309022218e41764ecd9d9a3b2432e8f4c9d9b196432f8ecca11f0484256508d8c6e198a0a5c14b032503be07980ef037d422e2d385a3152d42260a783750325421e1c8814f037d421627f8514a107053c1a65081a102114c22e8b3ea10325742288954a0ff017c81f507d841209e2828c23b0bb2414283dc5e1018e111a830c11720c141de19b9077073d41e619b90778f721f1a83ac0792077164c11d437986f240ea839c21f06a609643c787930f2e1f2c13386eb073d41c60e58fc10e321e5c3e283a0a0df1a2482d506d8092081a835c05f027141a62cd823ca0cf1a0c35a50658eb61eba82ed05d02e515ae2b58206834f087c0d3505b843e3f0482d8336a0c7053c0cb50618c760baa82fc83902e941763b587bca0b71ee43cc475f8eb21d7a82cc8390d651e3639b878ca0af074481a5055807a3fd2829c7590f920e82828c59d0889413e2b983d6a09b054427f8198a0970a1c2df50498e0217d20b8c0fd02e1411e10c83a8a08b0e7c0ba90438ed61f32820c09f1f5105360a5814d004140fe0888138a07b05440cc503b829e3f72322c6450e151836306870a8b9f173c13346e18d1e13f437050398e5a1de40f8500d86c6403281bc1410d0a0cda81ac7290a2940ce2c98238a0631c4c817c39f205b1ad4815c8070f8d40a610f83368a031c7c2805027807a0f0a812c1f320471e0c3ec50219ece0bfa80fc69b09cd407607e8134a03718ec08b8498814700e405150198eca1dc241cc76d107134fe69f82511d09405e3b587aea02b175c2fa50138aaa0f02808cfeb073d403e0898138a01b1c4c1cf450183a2140428a500b8aee0f5a804c1b501ad401e0a184f30d06134241bc7c3106d40162a582511f1a3e5c2d8500383aa14527dbc8090f2e1edc7db8266834f1a1435a81a7105a1e5c133500181fa05ca7ffc1c51ffb1c641cf4feb8e9a1f327efc39f04b61e4c3e54fd380f602a27dfc6e7073d3ef63ad87cc9f73064428a4fb783460cda7cec1430d063e4e23084ce9f1f0fac62b4f798b9e09a2399c7fd0e653dde34184ce9ebf01f404284449e7713a428a476f8e6e1dba760c1a90ff121162ea85f4908731742408c8c908307a47f5483f89763dda41ec0271f6d05a601681689077151c7c748318a9e3e1a417c5471f2520ae0e18f5e9053141479d47dd80e21f721e3c3b7078d208e1c68fde903b0e1c7df481783b63f4a408c2511f711fd61258fbc8fe700cc7bc47f183b63b023e8c0351f39039e0f380e68523078414841ed83b607b21d0c3870741099e1c682668457077c115422f83be08ba116c1df045910161d7840485db0e2c176420783ba081a101c1dd040508160ee820484d30e341344263871a098a200c3af08010ba61c582e886670e241994265871a09920f9c1db03e507be0ed81ee8453077c114429783c20a5a149c1e105250e761c3839c87370e1c1cd4399870e0e621dfc3ab077d118e1d8846288cf0ec423344d18a0a1342266c50509991f3e3e887ce8f3f1f443cf47958fa21e523aec7d10eb906a63fa81a88ed71fd43b547c38fea1fc23a6c7f50e991d6e3fa875a80171f0c00547838f861e0a3a4c7c30e911ea63e187a88e6f) (ReplayFast.packedGroup 6 0x12ec31b81130d0613cc0a181c10e1e199c41f882500921f0c0d4872d00da1342030c04902560182603c4810bf23e1a5c5cf97181a00dc5c5881b914a206a5c5c2af215a149c29985f7056e43746038b95173e2e2c23e862110621a7c2e08b9c980f0abc85680e9056e437460f8c3b180e17dc310869f106230e45ecc52717b12f461c8839517a1307e01c8c27007211f42438f7f183d309e61384771efe30da873c65b0c3d439602381fb04353e5e1f583f916d530561c883950b262f425b7c7830fe12d567cb85ac808f30541f08c15008e2d541fc8b6e982b2de40238b5507c630525e6cb83179a2e4a870c6071fc1437e182890ca1af14cc11f50d586120c2c51f50d38a561702865c39107260e544f7c23913de08da5dfcbbf0a8a150c5dd4bbf981a15445df50c58e6215fa861c5530c5e14cc2dc50bf8a4614ac2de50ad87220e4c855c0e9054540967b981349f4b16447d24bd98a6617025ebc5530da618ba5eac7fd0c3d2f4e26a846a97a301e411f4bcf80d202525e6c391072a2f2e2ce8085047d2f2620a85ac978f26fc5e2cad3060a0c245864bc181b62e047fc883c970315045c04bb98e6a1dfa5d0c54f03e523b6476830711dd1f6e06d87da970317ec20e4b678fc21e0239bc7370f012d561c98395155315dc02b821293df14ac00a821293c316447d14991a04a0efa452c78303e5011e45280471742263601f83c28ca716b4402878303dd0bb63bc87810efa3dac3a388030802025422a85ac84cb410c0b9411580d61e043a38098808f011c08a8bd9091a2f2c176855517ae430c292848b17a6194c1328bd50efa200c2408bcf13222ee42a785eb0b5a10b420a8b81179a1ebe26a8fa285db011c08a8bd9091a0bb2198c06b1f2104565ea8b67022a0fcc176c3c1179504562ac8bd507e62f2a023d0df13222ee40198047072604545e982650ef21e043bf87a10ea61ff40818101066227845ec82ed17921b5c15e8bc7060a0c2c56e862b0f5d0bb64f790df022a2f4c13287790f421dfc3fe8991177200cc3c087530206040419889e117b226345eb90c30efa200c329804716aa0e441c2839506aa0d8c2d5871915522f1c1558bc5052217fc2fe811105da1eb454f85c90fed2aa686f826513222ee401987810ea60404023839107260c1455d49efa1be04545e982650ef21e843bf87fd13222ee401987810ea6040c080833113c22f644c68bd721861df44018653008e27bc5e4816706c62e042d890a3084a2f2a4f7c047057a0ac45e38bc5060a0a524f0c047038a4354310861f06c61c4c1858bc9073a2f1c3e482a50f5a2f148488294931b04545e985530da61ebe3d78b66914b2f2c1f58bd48f5f26445dc803321be09943c087530202040c3bc87a1008e04ac0968bc717a20af4155867117922f1431783550bee0a5a329c99117720e441c790cb215a2f245e0824504862f5c5c086d903220e0a08ac991177200cc08a8bd90a9e07cc08a8bd921aa26445dc854f21be00cc3c0877f0ea61ff43294115a1be26445dc803316ce09943c08753020604040b5812b022909964c88bb900660994198c991177215145ea4265932207cc5dc411597920af45e3404784ca2f240238bd9057a4392023c33117a626445dc8bd50a8a011c08a803303e21dfc3fe87810ea6437c86a848b0ca7040c310869f21c10cc61988653204e2f2a329c65317b2011c08a848d21a5194e1328bc9066215960c88391071e158e36b83828663158c19890131795158e5eb8b8117aa1c2437e838f0bea17ac2168b0a883b1964242861e86632e041988bc104ca2f244c88bb917aa15140238115006607c43be88030f021d1c3a990df07220e541c78a35149e089c2b18bd70aca10c420e8bd3179a1b642c883830b82057c2a98103091a2f622b2c99117722f542a28047022a00cc0f887810e8e1df4401826517920cc45e08391071e293c1ca8a35044e158c5eb87d71efa43145ec815f0daa0e0a2b1c391071e10cc2d8832d21890cc61328bc913222ee45ea8545008e045401981f10efa200c3c0874707220e541c79033047208dc5eb858100c610cc04c85b1065b057c86b4265808e045407c81b1036e0e3c1a882651702064c0b389e084cb09945e2804713dd09964c8826517b20aac10d426586a226445dc8bd50a8a011c08a803303e21dfc3fe87810ea603e41c8838f0c2e435416a90dd179e3dec240862104470d745274115808e26445dc8bd50a8a2d541c88385072a0e3c5d090e506060aec16182a917922f645e281ef0efe1f0408a86590ca6195c111832d06562f044f790ab146a08e45c08bd70b02099485f422387220e4c1c78ab713420d9c8488111038208863d7875b0269045602390e5064a0452093c77f0ffa187208ac38f14d5011e5ea83910dfa1c1c1ca838f219642b45e48bc1008e2e8415d82c9178e2f6433b865b15ea087c5544047a1be26445dc8033215a2f048658bc917aa15140ed8b55070a0e541c78b6703e61de43d090e5057a0a945ec8bc521aa0a5c14a832f0662088410f8223114a0c943ba872d131a2aa42b18565008e045409386571d8143964c8821aa15b26445dc90c9206642b2870c15f07220e3c0b590e0a1c710942d850e187062f2286ac5fb21aa2f1286fc0dd01b62f3c5e290dd87220e4c86dc0f50c260a8a86cc5910b71))) (q (q (ReplayFast.packedGroup 6 0x11c2a8803703e61df4401835107220e4c1c783830d3e19fc15e86d70daa2ff461a82db048a16242d58a3d147e27742f4832f0d4b0714822467f871e0e441c1869f186e1b6461e82450b1219fa2b1c1c50e3241121ffd0c907220e3c5d18489091a2f945f4832d8322158a0b2c16507fd08a61c8838f0f021dfc3a987fd02060cb4310416584520fac0b28b6306a207fc61d4369852a0a5c16d832f02ea410c40e41ff8aa200dc02381f30bf6036c3bc87810efe1e843a987d70ffa0a5414b87d102020efc310861f05b60b9419781c1098613ec38781750cce20843b3416582ca07fc5d280470d460b6c15e8ba683ff154401b804707220e3c0ff836901b61a8c16d82bd18021b541c1815f0322040c5fe875108321f541df46a387220e4c1ca8abb1536087c52243698aa200dc1c8838f17ea1b541c1819117e210644c841ff8aa200dc122841b045505960ff8551006e2fb45d580db06d2306c122816486d3154401b8391071e1b5435141ff83fe0da45da8bf50aa200dc0f980db0f021d4c15e8101180204ac5be46a38706057c2fed0b502050da636a8a5680e7038c03943678aa200dc0f8422b8e720efa0ffc2450aa200dc0b2c1f117fe1e02039c60108c901c60388c0307da2da2038cb6500da06c40db8071171e2e1c5bf8193006e154406d807303e21de43c0877f0efa1e0c3d087530fae1f0440182cd05aa07fc14b85f702ca2e741158671172e0fbc5cd422b8aa62f5c3178b990d3e05ac1b541658f42036c14b85f70a3e0a443c483ab16a2011c0ee8391072a05945c18bcd083608ac1df85ad0d3e120c5cb86710c5e149411f8b9b00c615f439681fd154507fe06d83ab07260e541c7832b17062f341b3810308fe12242418b9517322e5c303867117ae2e74115835713e207fc4fb436786562f345c180db07560e4c1ca838f02d60d741aa8b9904562e743698acd155607fe14781fe8457106c2c385b083ff011c0ee8391072a07fc0fe87730e5a1604031823e80e709041278b8320662e72038cb6500da01cc5d4803317d62d6416682d506d201c4608854b049e07cc3bc87810efe1df43c487a10ea6200c1b381658f820c0c06d8047070a0cac2c48165052e0a44115822f0d4a1a8c2fe82e304c2097c03787f915f606a40e0873a80e3036c019804703ba0e441c98395182a2f84120832b14ae221c51e8a33181207f4038878d1fa90da65d48391036206dc34f8369182230543698be11816065c120832b02d6277a1b4c03316b2152c12781f30ef21dfc3be87890f421f04401816506cf43245f0416581b6011c1c2832b0b1208ac117829706d20dac14885ab04c2097c03785fd0bfe1c640b282e31d8101ce16682d500e608a61f58bf280e700dc2a881f30efa200c3bf87c10ef21e843c487830c2e01cc3b08229048243ca114d0f306560d9c11582290a3e134e004829686cf0cac7ea8bab0756134c5da858906ce08bc004829089a70e4452b8a510da6108c5d84367808e07fc17282e304be09841958b5303ba0e142c4822f0ee601bc2ff83670b560da41b58719038a3b021b3c32b153e134c1b34a578aa616442e044d38e26011c0ff82e504c20cac7ea8bab16a607741c883850b121ab4351822f0ee62ec43fc806f0c021f0c5d684d309aa295a54fc391071e0d8c527473b86561f041b381c90e260e843e687c503521ddc070806f0d061cea3b0c0370aa207cc3be88030efe1f043c087530ef21e843c48303008e0e441c280db08fe122424183ff04820cac1488fd5052e0b8c28f85f7045608bc12f806f0ec22a7c56386a515f603f41b381c907421f243e68759035204e41f98b5e95f70e441c780ff06c62682563c36b01fa269a54fc69f21c51d8654f83250ec218ba54fc5250aa630d460d87af18491d86181869f06d603f40b290ed16ba1b4c5b043ffa1920fac5f340738aa200dc87a90f703e6036c1d5804703ba0e141c98395071e1de43c087530fae040c08083bf02ca058c0b58a9f06aa2b1c55382e3051e07fc0fe87750e5a16041ff80b117a201cc5ab8760953f1e84181804703ba0e441c28393072a0e3c55d8a9f15e20a5c17182e503fa0d8c30085ff0e5a2c04058832515fe130c38b8663104a1f0c0d484cf16ba13f457d50f781b60c0c2a88037008e0e441c9838f04820cac0f88abb15e21e04172875302060404192816515fe130c87750f5872243245d1824106562952879d0c9174543c63e788268f530a5c3d48772a1df1c5c33188270f9e0e82876c04707220e141c782e303521f344d089a521d71c5c1d04a5d86c62972874c4d508153fc61b08a3c9f0f03ac0844f7f8a4a14cc3174bbb89360f5a5c5c51d052901b60368b8b16cb2eec1f68b64981b1cb43a74bff8fae10941df4b8b856a01b45ff8b8b07d630ea5ffcc0d17fd30863c28204981b0fac1f68b7897ff185c1c886fd0e0e0e3c15982ad054e2ea46018bf9181a19dc5b5865b02563fc25c5cbbb056a304a036c1eb177e20fc5c58f9721ba2ecc6108bff08fe03745af803703e63dfc0364bffa1ba308423f80dd006e30ec1558bff03e63dfe3c08753020204ac5bc4c398022006c0524c27802a029260fc011003602a25b1c3ed16c520fe7cb8c0c80db07cc2fc848101ba0ec402381dd070a1de43c0877f0fbe1d4c3fe846308ca3dec080861f0c42) (ReplayFast.packedGroup 6 0xf4020803f001e00341dd85230a7a14942ac855500960cc423d84750902058424a8d051086316c1288f8d0efa200c039851f085a3e02039cf8d0efa200c3bc87df04a203740398ce9081e1324233849307ae132e1f08ce0892b0034007833108f611d424083f902c10da621680cf01350586292853d0a463d347208d9902c2340a188c06b084202520b0c00d1f1a1de43ef878503b60374011800f0762058472e80490e5a01a40358e8b1e6e103c264831104ba081428e856d08ce3cb424983d68623003c11d4161801a3e343bf87b50f021d4c3bc87df03b6037401183b106d2084c16c82171d9604ac18680ff0622071438b816702c20e7c3e487cd10421f0c33086ed0c6e18cc31a84670eea161c268436984ba09ac4088e8a8663149424a8de71bd2369c6388d1304a23e343bc87810e8e0cc46ea840f0992344c3ef85f90a463e44004836908cd12561fc8c7318ba31d461f82511f1a1df43bd88030e6217ac29e842d0a3216b430d90b8883b1c7c36e432d84d608ea039c5870bd62f22025c023001e012c19683f900e50f2e2b48049040908fe0358587047d01ce292853d18e6317463a8c3f04a217e47c687790f021dfc3ef87470ffa188430f88310d3e1a9c32d8c6518de318c1528c6100e61324207850318d6057c035842101310cb6292853d0a46008c007800d01ba0cb42fc83f9092a322c62083cb0fbe205464585f9083a20ec6428c870a1210b42f58b2f07c217d463f85d507a90f2e1d8846308ca124c26483d7081e31fc640856700d6161c21088d307961dba24ac5f901ba0ec40ed849518b2158c2318465092613241eb840f189a313c2b385870996148462a87fd0ea218847bd85658d3e057c2814495892a158e5b787e2892b15942fc80dd08c6119424984c907ae103c66f8ce7092a01ac67b83cb0ac515962fc80dd07fe3e343bc87810efe1f7c3a987fd08ca3dec310841d107613240af869f0a0633ca241cc0702ce20643a98f7a880316241258efe865b0cb41fc8c5a865b0cb41fc8d04865b0fe46468251085a29c211fc4210801012e2918023001a0cb411f804b1e9a39046cc8d031f1a2d9c06e8023001a3e343c087530202040c09581671d963bcc241849308c618041528e9c89070f5c1f18f2c8097037429e80230bf2012c7a18e351b16076c12885650fe611943c0877f09921d4c3fe8f7b0c4220ec0af869f0a063d02025c5250a7a148c011800d090638fc6808d970aca17e406e8023001e00342318465092613241eb840f1e563cd4025806b0ac5120e2fc80dd0a7a148c2418f6918ae1594231849307ae0f8c6bc4565914a1f8a2b1c1db0bf203741d8872d001620543f183aa89070ffc64485f901ba120c23187df102a20ec71d850b085a033c1f189451c4e3ecc1ea448387fe124c1eb840587c6389a1ffc5f901ba076c12887f30ef21dfc3ef87fd0757118c30f84930ca2131a196cde71bd2369c6388d13065a0da624983d707c6374a196c2510bf23e343bc87810fbe1d1c23180091f2108fe19683d709260eac11f8d0106d23d321d5cd9918ae0da60968368847f03741d5812d1a0608fc64443ab81ba0da47208fd11f190da606e85f908c61f8c197c75502010cb61968d791c4e3cac7968cdd04a204b440b432d81ba12541f28d011a06322462b823f8bf2076c128846316ce1fca114c64d211d089e0f8836b0f7e1df20b2c02f0052312a038c4d51fd901b62a8803703e501165b2806d00e201145f58ba90066036c0b282270ef22efc0f94227808e1e143d082950a3a081c0248b6a8407153c2fd81f3052a07fe3d0877882cb2d940b28b8f00da2fac02382db17f207fc10190c917c2122c60581910916302c1c88395071e0e0c36c8c11048a276c07e897483ff01b45f5804705b62fe45c790c917c2036c5b2803306a207741c8838f03fa0af4609854f0bf6122c0f98c0b0ef21df40c887a110060e0c14b869f0db20cbc112821f044e304439685ab10d6158c445416580da2fac06d8b8f008e059416d8bf903fe17ec10141ff83fe080e15e8c1283ff00cc2a7820282cb43243518be0808b01c45b2806d008e0e4c01b855102ca2e1c5bf80db03fe2e0c1148b8905b607cc3bc87850f420a5428e85f70c02081c5ca8045009a2e4411f8b97090604bc4cc423f87220e5424d83d71fc214ac00d823e845308a4246832c845308a4196c2bd173d08a60368b8701b6154401b85fb040708a40f941ff81b6154401b83ab06a2011c0ee8395071e080c1968b89057a2e7c2fd81ff0ad21f6c0f987790f021dfc3d087750ea61f5c3fe829702060efc3108227038213ec1b48aa6865b011c16d86a285231cfc3e2420381b6154401b847f0912120c2468b9517322e5c5cf860704060af45c44203808e0b6c0f987790f0a1e847b582950522147c28e8203040e0894022804d1722126c1e9846b086e132426a8405172505961c8838f02ca0ffc5d28489091a2fc41968bf687ff05941ff858b0aca12245d9456582ca0ffc2c58bb3186612342b28c3a8b17011c2b487390cfe2ec40c885e9174e162c15e8bb68b17154401b83ab008e07742fd847d03e62eb43bc87750b02162c3d78baa8bd3011c2b48551006e0b6c0f987790f0a1e841038007052a17ec2f4467f890e19fc5db4739891212342f48191186e19fe15e90e48bd3)) (q (ReplayFast.packedGroup 6 0x2d1605e844295cf02e402c499d933a0c1c4d7479f95ce1e7a4e7c9cf07f20f8466c49cf99ea0f8c79344b7896e12e426184bf168912de25b89cd0962273a7dcc56f07a1178e29185e29f3b006400a800d041e3d9c02c4af3964228541ae8af29607057454f45e38a4a178a297c14302822c0a0f0c52f03c13d1e38487010df63d1a7cdc59508193ca679483df1e253e16384807580ee01d40df4f818e123b0461d8f8a8193003400780c89eeb01441ea4f738b2e08ea7b4c081037d3d1e2b882129e830ab41a74f3782f602a279ac1b305f93c8e006801501513bfe1f98c529df700e4054801b02113be61508bb69cbb0c2472e4e9d89821c5c1858e9c9def0c2c260881c9d83165c11c4e9d86be03f427b87fa9cbb1c3c0e084c101fa186c6194e2d80320f523fdc1c10ff60e72715c1ad0a29207607e81c906c613e440e87fb8f921f343ac876b0ff530ce08886391865387610e834e986f055c11d453589f230da0f0c5350bc5038e0f080e29c3716342dd4e17829e0dd414c834a97a307940f482fa96fb165c3d447fb97a204d23f7c50716fa1a0c3f787fa9c2b13e45b5835d028241726eac58d0b7929162ee8a4499e70a841a54ce193d60d8c54a49838e1e186c3314981930212c44c14cdd860a293266bc0e5021133266648989097e2a22664c4c3097a2602254c317041212a2643c57d0dd1320601c810889530a7417d44a78df61c1419286250ced047e25484a7023e0f522ffc5ff0c41292e86a8a4a877307a41dc86130a75226e44c889b0a7531ae0c080a898c30a7417e46e9860e026a267c689028e133a334ce2707be387a332c6690dd21992627c61b0d6530f606481be823712ac08d84a6987701f411d44e79fc2139a61bc6b3107320e40b943338d0a0cca55dcabb1e360f8477d4ba7864a2e9a61ac317184930ce812866286730ce411c4a6f88a611645374c2585323e0a610c1210601045e08b849698371b647e14c158df61c141918676863b0c7433b4c13898612fc5a44ae786160c145734c11862e0b5a606c45108ae29ba08dc11b08e1302e14c873898130a6439c8b5f83660c02270c11116bd055627284e102aa3f8224cc6370931301e0888134980713f42724c01903a40ac8334bff87e60f9c70a4bfd806e0efa5fcc0e502452fde31c83090ccd2fd63af813497e703c40df4bf1817a01dc03d8a9f1766110a5f6c15b02a611c25f5c1391ee6198a5f4c12105fd2f9e262867c97cb0fb46804be198421de25ebcd011e320f7c79545f7a19e1df22b6c56d0bed2f3e0e28363103916b63f787c6833b00bc2d68bce82f300bc2d6800082ef050c82f9066827705dc0cd8178826f04ec0ce813697a306840b9483d81b620f25e6c3390705272671f8c8b07e6388225bc4b7097a27225e4cec919720fcc7584bbf965e1694599481390260fdc1f48c7c902732141f68e1a8f2b1e544094bb782b60d3a04bc0971c5a388420c8e3c976b18e47ba8b8697571c5c0e48baa9767015425183d6976337345638de88fb700343ed4bad80ee05fc0544baba12218441ce4ba9860e25da5d3c6fb0e0a18ac33b4ba5804e31f25d1c191014d2e7e1f383f31df12e7627e8a909737196c7a34b998036028204dc6390ccd025e04b8e1d083e385a04bc41b085e38aa000c09b0002025a3fbc7f70ccd2e56410880c972701e40524103981a040a5c8c1cd03252e3e2fd80db052d0ec606d829481c70ec407146538a96194a176c41505d92e262a090e68ecf12dc3b344838a8e120a1b4c02506d12e1e0e3907e970707447dc4aa387da2a8a115c55104551256016849496ff09248604b7d89da3e7257fc11d15fd2dbe1af8ffe866300a41984165806e05925b5c35d21352da60e8908496cf07148064b6583a241323f9c1db0fe52d8e01e8fd28fa312043e8422d8b1208b25b0c4d5081d2d7e31c82ea96bb13fc82b4b5983a214425abcb5707f20f8466b4b579e460f8c6764b5380aa0f4a5a8c56f07a92c0602881be95ff083c17f4afb839a02e40df4ac7890e12346f14aa7954e2b1c55183e119a12b1e5638aa787da2a9a563caa319912aee1ed83eb1e592a9e1fc83e31ded2a8e1f583db19b92a7e05e81be9537072409a4a5783ca0ed42bb868c91d307140e581c911d129162ec853a93e3182431749df80f208f24edc6fb0e021b6a40fc1cf07511f4601987d0852b17ec14a45fd806617f23f3c7e7103d266601981f28c3f120430f47a980f208ea300c27d0b5d038e07186010f51264614385ba92eb006c007810891a70a2410b8278914b038c14b486b8b2616ea421c02f03e11fde41087f68fa317e43e88f7a9063148c86948198aaa3fea3fcc01108d91f661d18382865f0cbc3ec47db802a0282115c03704551f467fc86208f7f084429d45cf816a173a3d7c71907351e3681586b281d703ac236476f8b2210223b3c63702261c5c18583a10f921d643f48821027212641f386668ec31a6c0ad834c8eab1c4c341902e8bff17fc34282968e77015c805473986ee3f92351c7230cf919fe0778fe08c6b06ac80446338ea61f8408084bb08c517de02682048bd3090c65142ed80d6161c17645ad8e8e3e122d5c7e10f4d162e3538f9a8acf012c1e045638e0a17d2290c24d03e112560b38f7a88cf164c2de43318a8a07c20b0c591081901ce2ce840e8097) (ReplayFast.packedGroup 6 0x1a140cf51178c120a8a88ac5230a5616ea708c2491c2141de0e18365011a05da3dcc37d0f330c847e2419f86a6087c38c85c90f32099c0cf81a320ed1e663cc87970f721f1419b819b1ff9444e39285168e6f076c024873703d93a9e1ab8a2e87b73a9c75783db1d691f462a787d080c3009c0304483805a120a2a4c5510a9142162d09084a0bb1a4482e500b838e402a601c68f180512a632384a889c30c242704ef98d2a3be25f4c64d17d10ffe24083fe9edb0ed47b6463381ba18ca888c2cd0daa0b4a887c6d90da60b5a6a8c42d082a35426c1cd83084a10b420a8d68a21b09446f64e13831a3bea6f7cd1d1c2534ee69d8251049637c269dcd3b048a347a68ecdef1a39433e2ca84089f0b297c7c289e29e0738fc8678d969b07360c20b84271e05360e6b984111b0537be1298249049e346268ecdef1a3a091469c4def84a237ba884ce111ac6090c7374fbd82723ef41cc4d6b890235aa880cb0906be28726d5cdab220138ce79f847f1bd136ae120824d1a75368e6d18e331b55368e23e848d1b4534fe69f910895070a6478b4981930212e425f8a82a21703f43fd4d579c12355c1218e689bdf092c1298deea1a7442c8694d3f9a7e37dc1258d24a217092c1288c76a2133a146c682431c6d35f621684151af9441e08482d2a20b02ec06b43bf890e0efa881cc4d07ba315a3b3c1c90ecd44066f882471a3d295653189e706aa2952621c241188505660ac8160a1ff121c23b8cf0a1fb091c63b50fb8a9a3902608c2d718220b3a177c2d705de0b5287cc5451e9915262a485431c7d43de2a2854b0aa23c6287ad0f518ce31b423e8c74a1eb43d4246847f19e143d666a90f38902332a719c47f1c6543c62fc86209c3338646d084811c4543b60ad8738a1cf409c55350e58bb23e8c5a250e39b9a0fb46384b1f963e32641f58ca0963f0fe458f50d5a1aa33141f58cbca1ab0fe41f68ed8a1a7310c1228c40932f0c1c4cb50cf84863a222f4cc590bd2322a69fc2451a7d43067a183f919ed09de13b8f729b4b36940958e04815710ec05550b99c4239dc1208eda9257090477446138c2624aa85ac03318cd426e2a581f2a11f0b3436b82d2a10b15247d84b51949625ea4b8cb5108ae25c25a8ca210896289a0f0c1e303ee008204dc28704fa078404d80b9017a2d42562c30915892ea65258ba9131141fe6ab84171d7141761bb834c96a32d4413e82870bc60f045534ea787d60f847534c33861230ca4b8c451143525964b28970a08b1eec3cd85cea02f17ac7f6cd6304a23842709cd651ce2090c7094f8586aa0d7c5284f478e2e41141d04dd786b22bb2077c0ef08d9318663089eb06a628224b2c30b12c92c0e009801d0151026e04d8a2d83aa035a04dc27d01aa0a1c04d86fb0a02426428a84fd1e463d1c31690a31bae17645168b029e8f140479186fb0a2a13f484c87010dba0ddc58185e31ea2375e5a88aa696071c242ec85dd1f462fc422180a9176600445814dcb9bae11f46e54ed18e320e826bcc30706162652174c63905d1017602e8138982303a40844b9587be35e258fc3ed1ce928b61bb8c37145a07a45224a2d86ee0a8461b409b8a02026c2c682870b7a18b413e85e303f21bec0ea85151f661b64608409b8b1a0a1c2de827d0bc607e404d821b1e8e003400a80a906f307547d9409b945a0a1c13e82830b1a0c9418b821901360de42de4b0d902609347c2409b860616342de85e3017a18b429385a10df617140ea90990a2a3ecc25784e90db2021c3d48efb05aa0a2c7f68fdd027a026c58f84571619026e5ca809b135d2e5604d8ed082e307040b8409b8e2a115c2be8ac301362e542f74ed19596285458b84e10382405c0b843798e021bec1c0862d0dbe09f414385e3017a07e429381cd062e3ecc3d4818d06f23b42826c7190bdd3f96314867698c30d7c1aa8a588f7f0c5c5e8812117d231843df419d8486067261bcf17186e3f927c2cd8b1dc30fe46294ed7835a06e406b4c11862e304410d82cf00720bcc7c280a89da33fb416a4a2d850e09f42c686fb03aa16f42f1862d2132140428a84e90db213f47d9827d050e16342de85e3017a15545d381f90a46168438485c5010e3e8c77d844305aa0b5c6088bb305160c0c54f813d1da2413451683990f9a1dac76b817508ae288a516ca2d0e323b82516ca2d06be2a4a770d04d07421f343e5876b101e3b5c2f7845707d60fe44df8a23166203f46334ed793aa28b40b88b489da31c5c76883a10f921f2c3d6880f1dae1a9482e8ee09daf1c5c1d087cb101e1f343b587c90f5a3b5c82ec57d0bdd3b5e76b8ee106be05c44c34ee192de13844fd4ed7950e0d7c5144ed1839207144b5845712dd27f64fe842308263b424fecee108223b5a41cc685028220e435a497193fa0c144b84fed9fda0a8a826c1c9038a25c255fc4f320cd26964d28305157d2bae4ec830515d5123e20d848ea08b43c4332502f89862e1a806c4c3201940962818514a01b017c09b500189f24002805c1c90382240279ac10905992c1e2298b06925703d4238492789fa1b6a47bc2991e6a0d2a476c8f711da0c2c184892691ef24fc47b8305125540260d585149fff074428b4ff9853a1852452c5fb114925964b4830712c9264e4d0830713253fb63848f2781da2fca66cc717073907861da83b703c2)))) (q (q (ReplayFast.packedGroup 6 0xb42020cbaf00c230145cb8167036206dc0c9919d107e018c5de8041008e06ec0de839305822fec7fa82db185e094c4ee406f8ffe0b52031c391072a018c5f19033179643243ba8c2e80c701846028063008e07745ad81bb072206f41c281b1036e0e4c1ca838f0656221c5278a33147a097c13082e305ca0b6c0fe8bfb064a2dd44bc8c2b14b600a40e487f10e2e1de41d087c90f9a1f143ac81a90eee04d4037814502c60364343814880c7093c120919b185d01860dd81bd036206dc0308bbd00c60b2415d8bfb057230bc1008251048a2e5c8648be2857301845de81b1036e06ec0de806305762fec164820120662f8c8ce883f048641545cb42018e0e1bf433c8393071e2d42031c061177a467441f82b9172e018c617855520662f8c1218201075e30642c885c1111e1b642158c2884030ae45cb8061177a018c617903317c6090c0348baf01b600cc023873716e9018e15c8b9700c22ef45d78033008e0e441ca8f8d04a2152c3bc87f517c62f2c11c82371832160403183af2342080415e8c308feb01845de82b9172e2dd47c687810e8e1fd215cd19d107e2ebc0308bbd00660ae48d082bd18621fcc2a787790efe1ff48cf85fb21922f8c8ce883f007a011c41d8589185206447e980a91832018c1d78200a34306ec0de86fd036206dc1c98707071e2fec33e8b50857343245f18061177a467441f8245233d018602381bb037a06c40db82c7058a0ae46188baf17f6036c16d829500c21e8a8cfd055185d0186023839516ea0184615519d98560fcc5ba519ba0662f8a5bfcb7f0f121de47c6477598323ccc5cb42018f4207742fd80db0eea1cb41008294a333183415150c78bf20374863519786760a8a290c54f0a412fc60ea807b1f8e1bec38485dd17e242628cac79f13a9464e0d9834aa3231c4c0a184f30d49463e376833499e71a54679518d89d23f0a3cac0930b52096a12bc2570f2a17ba8c5c2371ed301f47b45189862a2fa28c3c4d708d53cce2a58f32a30b184c1144137826e414e0e49052a30719342635181885610a46b9517f8a8a07ba8bec427085a3c628bdc591081d2fe65fc81bea2a714dc29485c0a1f71bfc2564d299a5209046a14d93884a364a5d4c36116752d465d48b508a87150c87d4f33805e09448a94d7d9afa363420b8f32a2f3169c2d48b4aa117422c54985a9169d12c625889b7165a12ec5985177950211345494b3594be29e4185897c896312c425e8b34a23f079c88f5175872a1ca42eb870a97e70e4c08c8bf31a77190c17e429b85360be251acd3b1cee38841218d729117011c0ee8395071e222c51a81fd0e5945ce016816701312d562a58b551f1945c6182898697530e5c5d44d93884e108c6c945b18b1216c20efc1df00d21cb20cec0cf0339206e2a7881b21e1119606e84810bf2119286cc55521b12f865f081f0a2df1ac437785eea2db05440e884ff032d13ae2758828a0130c8c804516b86f61e628b4c2b11f05459e38f84fd0a1d16ce27e85b2a0bf417c3594ac983aa14424cdcac906160c1c4cd4ac9935a0c245644fd1a14a00cc06d8fd0a2cb0c547e2516382b61a6c1a55161836214528afc5530be94576481915b88ba28828acc5290a7218ba8abc45d22ab0a0c481505989f241648004c178ab20f021dbc3b70aa6305a816c1cd1f652ed61848bb4873b40b41ce5129a25214ea8a9c2ed1f19407e0ad901ea0130df41d44c038e3e13f48048c02a2a30a0c14289450d2f117459746938d261a5c29d51478baa1112607c0bd088d2dee305846a96db0394640443d887a06fa025cb6d00960fb45bd41098026007c084404b96da012c1e08c0e985b1c7c2fa4c238e4a143a60bc5910a752eee2f8870a96ef1c7c84c4b718baa3f1a5b6c04b07d60fe41e08b6c8097451c5b8804b185a0fdc5bd4b738e3e143a025cb710a4e2dcc0258c2296e70f0c0088b7b1fc20f8c24d8c1696e30fd41fc83e10a46012c1e1800d16e22ddc5dd8b728097012c1e1514f8c8219d28a6c0170211452e21e8f74a29301ec0525147a28e0fb41f58b7aa28f303c1fc8b6ca28b005c7f04f5f8e52143a39ec729108905163c4806f045e051439644038b0e100a2bfc5d51ebe40ea030c7b30e7a1cc42b485410cb604ac030857f0626032c2f283970511450e27e8fc2a2830e4c321870a976b130c5da4bf789862fda039c08500e544f602b913ca27f190433b513b802600740524e739ea6084a5ffce731cea0f9c64c4bb9977207ca334d13b17fe19a289ec57707a944ee6448c7d07ba31fa834c34120d1182e307860b0e153d8e7b18336a2731814301870aa26f070c1b2808d02e944d6348834e8d5f1a0c27586aea2670d841cf4f95820a041c0614f79816a3de25fdcbfb037d125e07e84b5026a3e5424b51318c7e18f429d4b8783960c148298b86a25f1c9c191912aa25b1c8c726863d0c4619da3a0c6370976199a188c3110e8208fa84bc1130c6e1c5c1d087c90eb21fa44108a9b212e12043314499822612ec24c511d8512031c2f0911ca2570dec40f506b838e41aa894c01d081d449e32084aaa1070dd4841411b8a46149c08f811b08e2005c1ea512587a23ee4891c5730e15448623b84871e7d447e0f28278a23b3dbc7ec827880a301441e9511b83960e7a808c1cb20220342719ce331e3538b62988e2ca233) (q (ReplayFast.packedGroup 6 0x229e1ab8884910322044348355110922061a9835f10dd207e44488d106b622e21b8c81f06e121e646c88791122232c470808d2321218e7f085b2903f207c428ce2d154e004c29483c4903f031c2f0911e86e30dc443188ae86e3207c440837122a61b6445390a108b22142440c8a71102078c29481e700260f1451a83bd1155228e38e884486e30dc44288459114d0dc61b885290a6e228614385bc913f2c0c6f7486d850e02821b8c86d06e2079c44081e3227637ba436c863050e22ba431c457114d207e143913a86e322041b888a306a60d844508f63116518c634786de8b8f13cc5dc449989420f5a1b8c8810b8e12641b8889f10c6171c4588309147a04260f481e30a5214dc0f38321059a0a147018e63021209142dd8ea28b8f0dc444f8a3d03d200740f280130e4e0c9c14188510b8e207c43680a1011a34bc6a782db1a8d171e141885103ca0a144578371113e07a4294801d0a6e004c2e3837d225e22cc2dd886d014216940468d3305b635322e3c1e3050a22bc14183270a52007429b81e700260df489788b30b760284527449991620dc444f886306fa0dec4598fb710d90dc618d81e903ca07f44568b9b05f60be431886f90e0a06b40dc83a906e20df44594371916228f47f1837111421a143878285115e12647f288808933218c283837111420e24419882d0fd21ddc24c85c70792111c4544fe58e2216943584a3d86420d441b888a103d2078c16782cd021222cc1ae886d225e4562084ca3d02113f8e7f1886d0c2e07a40f1837b1fc93f8e30b81e903c63f8c459837d1fcb0c8416742eba31e0baa7f1c15f1fc6185c0f481e302120c8c1694a5b8e22296a7f1c8b10c3622aa1b8c1e903ce0dc4436836f068e06ac1a486f70752218c0f281b30dfe0c0444f8f6311660c8c4588fb79cba22aa705c15b1c153d8e0f481e706ee3c5a35cc5db04f11ade35c86e70d6d3bd618a912a9da3087c2e48fb70bdd3a9e31c81110eb21eb4410813509c2198c07c90949d0f126c39d4e7b86960d1c3f3c59b0f511d063a087e7093138f62618c868cdf19ac337870a814701ec0514e398e0a1bec33a478d8e261e341cd4e0b83d2079c34d834e9bf307140e1885691e7116c22688f2997b37e465e83e71db137e61ef83dd1989336e31a8192822f18ec08b4c438da6170261ec71b1fc917a686985e88f671ecc3bd4c3187e639ea1dac7270e460a221d9c3b3076a2a9a617c64305fd30ae0579019226d30a63218676984318e41838662983b066c7b14bb58e2a15f45da475f82220c243af902e983307247684c058e2e0c2c885411788c2045a5fdcccf19b60f7467d4bef87be3c021b8c371172d2f8e1ba906285a30a641684bcb86ba3fca5dec36323210996132911a97731a0c38986b2975f09447074b9b8c860bea5cbc14f068d076e0ed802f00d640e25c4c29905f60be437f919296eb0dbc7e24b5b8dfe1bdc33c4af38cee1bfc36e4ac186b6069a52dc5a5214d293e2d28d56947b073c1bf8fe294670c8c7e24a099892310c62049dd85320b3a372c9dd0dca38f24eec241049e3a1a447c3e71de9222e0638df8910f0a6469d480b84fe08ea3fac60f08d51f4618c8c2489bb1c2c26e81628eeb1b34360870a8ea30d5c853470383aa444a343c58d0b1e1c2a319c075187916761af890a8b032bcc2c08a0906c62c122c0c3551d4d15260c68b588a431c947ff44d38e0a1bec33e4495a1ee1524710853f1c3d120e71a865b1c7111d65cd8f4287b308ec11b83c78b360d2a1c8c5730c820f621c2d17d070a365a172c42505c90e168be84251ae10b9620a8f00858317ec14b42b99c0e196470542a788ea18ca117c32b09a608ba130c5670785097e39284c52131080640585ee83fb193461041dd85820ad47c141bb8aee085c7c1821282ef166426d840e810b02142ce823a82c7182c238414989aa11c2031c4f302ed0186182903e808301045f790dd183a06ec0de81b1036e018c61885f900c2301415682af054a2ef45d78bfb0a9e00cc24081f30efe1ff45c48c2a80c3018c618804117de437460e919d107e06ec0de86fd036206dc1c98707071e01840ee8c2f0d5205245d78163177a0a9c8648bfb0cf22f8c1248b5082c717e4240816283bb01848ce9055107d0186030835100c630c40208bef21ba30748ce883f037606f437e81b1036e0e4c383838f172e07746178819175e064c06e802d02ce12543a787510efe14845de82a720662fec33c8be312ca091c034888a83bb018c618804117de437460e919d107e120c5d78149a15a149c7fd406380822fbc8ce883f07220e4c85185590c120ad45cb82a3177a00447fa83c7185e3ccc60c406186a201045f7919d107e06ec0de81b1036e0e4c1c7814900c2428c15b82ab00c618a45cb8baf17f6059c4b289f680c3052434f8351233a20fc0dd8703037a1bf40d881b707261c1c1c786dd10322ebc0ee8b970326059c4fb806117f619e44b241dda33a20fc38183510dfa415436e41638a9e00cc5dc414982920e441c9838f02c62adc1ad8a3e82c70e441c983571fe105261c88393071e2b3456083531499018e85182b7032501860208bef21ba307415582a7055230c45de87d1175d01068ce883f00c62ef42ae8ffb233a20fc0318bbd00c20a2c02090a3028901060318bbd00c20a2c02081458432) (ReplayFast.packedGroup 6 0x1efe1d987be83c30ecc0f0488187663e72436c3b3148921961d98fea90c70ecc7d045df8766177a42cc3b31c9921261d98ee490830ecc420483987663ea2346c3b30d1920161d98f668b870ecc2e140218766008229dc3b30a751d262be909e8e8b0d8c5e7902b0d6d0bae3e487c50f5a1edc175416982d21a9c3a287490ffa2014310851f105d207e1be889c880b101464447bb83923ef20dbc1b70e1506ee02b81ba89e309bc278479b8632221a307c60f230d1d4607891968a8715442a147378e4e402214dc11905351ba61bb8a8281870ecc12e837101850ffe2a783fe8d130d7441c45c7a1ca303a2cbc39712c914160e0900089e3165c7c044d18e2e321a148c309205d04ee1828baa82131c5c37440cb828e41ba037c0cb0a0201ba065c13b0212032c0f185290a6e079c4348b030a0904ee08480cb109a07a40f3806f1e2e21bc1b8801d002621a4050821f027504260f481e700de3c5c0658799110221c2065c0cb03d2079c0378f1706e2007400981090522213c45488550142087c0998d38852304240f481e700de3c5c1488889110207140f481e700de3c5c4428141111a14a429b82870b7a225c37087191ffa22543e6868909e21f0c26884170d490a460378b03021207a40f38f1703c614a429b829111722204282c8a11bdd0a460f181e71a3a0dc42948537043e0d644508e7082130e5c14180cb03d2079c0378f1706e20074009884f10aa028408440cb8f320ecc2e380cb03d2079c0378f170a72078c294801d0a6e14c40098291099202842828885011a37bc45d91291aba3fd42088d5a8a0b0a4439b85c70f76050c2828371038602bc0f481e700de3c5c1c687510e7e06a43cd87c50f3a1ef4441911b07323e7c37582db10451d460f481e510c6220c0fe884885231cdc2e380cb003a004c3a880a110b2207c148888310c70444430485980de07a40f38f171182221427e808d1ac222ec27b88bc85231cdc3dd81410ea20dc42e381c3015e032c1c681e9003a079400980a1110622340478d471a5e2e3416d82908f77032c00e80130142207a3a8c7370b8e070c06581e903ce01bc78b8371003a079400981fd01421d443dd879b0a0e2f7c45f821f11251eee3dd881f1093224c0898860903f070c1b880af03c6079c0468d1d20e51eee03781e903ce3c5c45f811310c91d4603781e903ce3c5c29c801f0ea11e6e1b880af071a07a40f2873f03521f143ce911b07321bac38b830304ce2e6c45988c48ea304f40a0886311811b8638f86e08e6f032c0f481e700de3c5c45c8371003a004c05088890213087c08445c78f32171c1aa83591111171e0f481e700de3c5c3cc888111710c6e45c814110e1067e1b8825d051104ee0f38d39012221d2084c1e903ca079c1ac8e491cc234e404688570636214c16d81088267024c42c406f86e204cc037821f103e078c0f391531bde067c738406f80de171c39b88bb09ea22f2037c5c70e6e04cc3a8806f0b5222ea037c1330276207c0f481e303ce004c8a98def1dde063466383ed00de3b6a3a8c81f02660dc40f3821f1122079c0f181331a3a067e89d81330e6e16a42d2828711ad04ee2e3881f0e6e04cc3cc837103c600740f38013027621c4437821f0d0a067c43d875110da34723a8c6850e261d4460e90308277171c40f873702661e641b8813b1172087c0a090370f7a1eec3db876b0f3620b489b8a5b10ae233c44c8848827704cc0f181e702762c0c68e413b82660dc439b8b670f8a1f1c3db9037100e1f343b585c7103e227c457813a913f207c09981e30a5214dc0f382870b76227a44cc81f0266078c0f3801316e23f4c4564891a2a639c2424c5cf1191171e424813311221cdc38981e903ce0d1c0d583490dee1a040a7881f03c6007400980a10b8e34743e388071e761ad2448c1e903ce0d1c09e814f1196382c40f873702661e641b8838d003a079400988cd116a21c428284f31092215c0508df9011a30ac69782e31a8d212642481e903ce0d1c0a78b029093207c09981e30a5214dc0f389911bdd207e39b81330f3207a40f3836106ca207c5cb88708e6f04cc3cc81e903ce234439b835306be231c5cb887e8e6f1e6446881e30e6e0c0c18b8325116e219c47381c90e2e33643e48ea70982238239bc1e903ce0dc40998737043e231c1a3814f003e078c0098f348e6f1e6446881e903ca079c7248e611cc60b6c45b88d911ce0c2c433429185220e622e3c71322362d9c42642258e4a1452099c79903d2078c444889d0e26229c0998869038a2d9c3e38807044a0b3416780f90c2e171c44a8e0b110a1a140a08535112108965b387c9038a1c4c18181e3062e0c9444188611132130c75341338f32227445388890e26078c099830307361f2418b83251106218444c81c91d4e13044484133947a22143cc889d114e2224389884906e207a40f181e503ce0b3416780f910c245640e48b9b073e220c3e4830502221d647478e031c96398c099828d044a00a439b4a3d83d2079c5cb48a7911207a40f388a706c60d1c0a78868827707a40f1813b0d6e03e484948d983d2079418f8b9a914f229c44448cb83d207940f38349068e1bfc5af48b3843e226218dc1e903ca0c6c17d82f90df206b41d448b1839e40f2457c86f011a2152456d1531bdd22ae18b82f89153215c42a83551099))) (q (q (ReplayFast.packedGroup 6 0x2e7c66983dd19bd231e5ff88c71862326a463c3dd07be328245fc8c7117e3312463c8bf07c63b7a45fc3e107f232fa45dcea107f232ba45cc8930ced218665e88611d9d22de6c58eff1ad922d622288aba27a2a9a451cea51d42196474f489d893a193a44dcdb70256399243fc87f0dfe30f244bc69110fd21be8688acc8b3b1674437488d826204ac6f04889993e04ac6dc488583f6011c30682f50d0e14ea03bc07718d5220e0fd8047037e2014739487f8c521c6c36e42e380de07e4171487d99160fe471f487b8dfe1bdc33b487990f231f41fc8e1e90f30fac1f68c88831306240c081be90e321c41b0835f145516761b0859c90e32c6c1b28a1290df24041b2894090d325344a2861b129d219e2a98c428bfb03742fe48619dbe0fcc65f485f8d8e44e242ec4a307a5216e03a80a48d471a8c33d85531125215e06a80d3037d21565e682d290a703b4091479f8f3e26748ca485196260c1456b484f8a9e266208fc641023d20ee41d884f1af6090c73e484f848a094469e484d8d5a1462425c24f108f09346c6483b9a4238a41258df2906f055c0a98020894b1294827481f8106103a3eac30506162b4a3e9cafb1e451cce43280d68de71d8430946e7a0ce20dc7bb4679818609e22dcc26b010911de2dc84771bba121c6e4447788ee11e46e845b99b96379229cc4c120390c76321831c8a6f1034205859909c514c62988537026204b46cf453798f204bc62e45319b4a3212294c54b03dd141e3878c4e871b0504342905e865f03f42608c3286373dbc8284095917a0f52001c00900060252175c725098a453a171ccf30a750b8600d823c851f3df43e987a101b617ec1d8854d1efa0a3c3ea830917a90b761268be0851f3df401a832e80db01b42a8902317f90a3629985270b7907f60068c2683b30f0c1e0800d0a460f520d3c4fd2005067e38286fb0bba17640858678828f0af48b441338be62eea092cd9b04863a32085c62b0c4a14ea059c12b218d02c615182b10ec1007e15182a50ec1004e037835106e2069c00f885f06fa3d8c1c0885710aa213442781c50282004c3de87cd1f7e40a2009c371021602c4059801f00de069c42f8381109a3d8c42a8141109e087c1be8857038a007400980a1108e0d440f481e303b2079c3b58133024a346469a816f01f200cc06d91110e5a350c3bc909a82670dc408580b10166069400f806f034e217c1be884f070221347b188550282087c42b81c5003a004c050884706a2078c0ec81e706060af418b839910a61f1c1758791051a0a3c0928d1902ea05bc6a2825900661ccc41d4125803e069c42f806f109e0e04099884c8217007c03781a710be0df44278381109a3d8c42a814106e2087c42b81c506a20e3442e810b06060c5c1cc884b10a61f14088879703521bcc133410b803e01bc0d3885f070221347b1885502820df4427885d06e2087c42b81c5071a07a40f281e70216214c0928e4517b6397c17081a8824b0dc41c681e503ce04940d482e305ba391a092c1e503ce2f0c16d8bdc8217007c03781a710be0e044268f6310aa05041be884f10ba215c0e28371071a07a40f281fd05f2216c08585070351007e0d38371015e21440378351003a004c0a3837d1ec60e04050819f06360494434886f043e007c88d87c50f2e3f0443d871d10ea024444b9072803f01bc1c081e9003e078c009871710fa0c943149106824b069c037814706fa3d8c1c0801d0026028418d819f06e202bc1a885390a5214dc29885b9110a0504092879d0f7a1f3488d83990dce1bac38b833504d2226c16d88d9110504967b18885028201bc1be8381033e0494047888c824b1d343b58371015e01bc1a8838d02de034402581a9024a21822dcc1471ec616e422c88ba8b7302340d3806f028e0df47b18381003a004c050831b033e0dc4057885104ba41cc2d088a305110c6e0cf8371015e0e340f481e503ce16e418d88711172023410f885d170a34d469681a905c6042c45588b4833f072c0e18870828f069c03781470396070c468837b10fd051e0d3806f028e231c705837506de238c43f8143113a0234468806f06a2207c3e6876b033d207e037835103c607941cc83030435067e0ba84ed10f1051e0d3889d00de207c0a0814710fe238c1bd8b5d033d207e1b880af10ba012c1b8838d03d207940d4810b103e22ac45b485d86e2087c03783510f3a1ef4377c2670dde40a240fc11110cd16e6037881f1111069e2dc88bf06e2097414488bf10ba213c2d2871106e21724037835106de21548c681a6917f1a7c45f8850912f168442245b98d3e214444b85b9033e22fe8a9873c8b730a1434f845b0b71225e34f806f06a20dc44468897050a0dbc1bd85b9117621d4342814120b5225e34f915310a20dc412e873d051116e629485370b720dc412e806f112e44ec144836f117d23361eb8aa69197190433c48c98496390a1d1c3a3051123163928445088206bc28b84c507ad230e10f9045206d230630d80fd18e922fe1b881e711ae230c47285a90122087c6a148bd80aa2c02459c4f320ed22be37b9048915b031401048a9813e2e42453c7130b520d8460042d186ea0b42450c0771e6d227e38286fb0ced1a4e2b7912287670ecc3494899876641020a6c3b3029922561d9912c91270ecc898489187663e52443c3b32041) (ReplayFast.packedGroup 6 0x35ba6f7c5f5108a3e6a6d1cda31c312546226845b12a137962ef8278975f094c5d74d218a9e3d3268ecd1d1a41105e20b8d629bc33d341288d989bbb21c46edca8b14c60d8c4f34dd3964a251422a8b2e9ba33f243494bb780e63dba580c09304b11f563828bb68d8f1b1c2df44778faa11dc2458b008b77154c34386bb0b75372e2cc840882932d842998148976316642074ac78e3619da453cbb1158e229a2ccc5950b3105a6245816888db13542364dc9985e104a563cbb1158e12247a54dc78e3622e25cfc393173d36fe14c90ec9b7305dc385428f891a0a3a6dbc34321ae0a8a60ec2d7183a0b4a6dac987151a12d45434d9b8e0a366a6d2c6a91f31367e38287010c2a21b2471c8e30e1505e62a281789b371c0430a4c3d987a44525d5c86d088d229e78d848b1e251a260e080fd09f21a22363c5530d8e1a1c2de432f83820cba059c481016513be27788a68967072425944978382125a13ac2751755234671688d098431c5c61040b18c1202c23a4c7150e911e561b287948f7f19343df41a78e3e069a6c6c4d50a4a103c00d852708e135862db85b5050e004c29d457183f615c2132c1c304c90ebe0e0905883b70ebc0ed44b38966425a24bc113092d301638c8e3c96ab13046024a6584a22d524f4c9ed14d51d464f48a6488270b4c3a882d68823104c2084b0188f62c04785488797a2221a57dc30b060e267a56bc41b1d6d2196037886490b30a7c1a3439d8e260e723eace5515f63c1423b44119ac236d4208468d8b6e1c7442c868d0c89011e38e81fb008e07943ea497995ae1c2a33ac97912f5010602088930cea1aec3854d818106102a547c09d013e00824b1c96312f527b64f68363152d29761aa8a5c8a73070429c497993160d5c4bc49e993d20d8c5474d7f820a041c010496393160d8c4b14cc399860fe47734d7b891a1204769439b8e2e0e6a6bcc03d00ed346e0a68d1a8bef17dc0f84d6d8ba2174c085889e9ad34274237869a8ae3011c2b84d6782fe215a5e7c693179d2bc630d86850f19284e5788359142535866da8d6e9a7b34f41ea4d5f8486325a6aec14d17f1355e1a9835f1405353604e809f1a99355614c83469aa7435443c8241163d35462db85b50be6224c45c86bb0265353e2a9862e9a9b0e4c4028021037e03c41804d438aa6350a0b0c01b02c1105e20b8ee29a8f0b5484482a2979b18d45e647bb82221eea209c42b0826108c6b448538ea2214a6a1d1390c5d34f600a903a9a733dc485446498c9215e269bd0d504922c7a692cd25049e34941228e6e99e733cc6454d358dfa1c242fa4c5f848a317a697cd2f07f20fb47574cf399e6328a699ce631c06091475145638df2158a697ccb107d632da696c4151b0134a612282511a8131de6948c77049231ea694c245049e325a692ce111bf534866f78d29048e09346fe484b9a4a212c6af4d1b906e0e0a68cc5230a5a18ba63fc3f918fd345e1f083e31911342e6858f2b07f2337a685c3e107c63402059c027016533ce1208cc6925724ac7424cbf87060a9434d4c9b9cd209047514af797d2131a506cc7f048a326a500caf7141a28041ad8a18908f3ba44238e36997b354483f4caf988e31e41288cb8993f094471a4c879a4e092c6fd485d917a21740df4c6b90f644fc8924c699626231c12588ce989f0ab434d4c43990a09446294c339aae30cc125910c9867346c1228d3686730ce41694bc784762f1629283c0941b0d4c1b08a0c95ef0d7c1b2835915ed1f5610887d48c1b44e430682d48fab16d42db868d173d04c65e381311af226a2098c7d5178904be097813118bd08860888221212130c67a083829857122c6674bff97fe0e0a613c7150ccd15462a68551210a390a450c0391141307614c8382914b0a9415d80f688c71e843ef88a50bf216ac23180dd1b7d22966ed8b8f1d2d16ae45285ab21612ede37f8bb698033e2c8c54675912619d25ffc2a5069d10462088d7e97fb3fdc33b86430425226604e88988473166c11c4bb78b3e192a34dc69b176d239e0c388e697bf0ab41a7815702a6078203ac07501512f7603c8375046d238600a88e08c6705fc03a8633001a02925edcf830e7508e61a0823897af182c7f0443d894a10f25eacd8b0cb6363a18ec72706392f3e45e83d6979b07340ca4bc38ae239ca522c6c514892eae86581af17552eee0aa846a975730ec2958e72973f192c3854b978dfe0cf417e4b958632042c33b4b8d8a460252589cb1322060fcc5ca4b85917a0f4a5b8ccf71e1e0fcc7a14b5f8c860c6461e4b139ace35c41f38c4a9603122423b4afb88ee123472a46958b1e1a5429d4ad78c8a192429d486f90de2c8a569c03b17252b0e5e9859e95071a6429d4395872a1a4c7d748e38a56238a446c88d18e604bc67b44759d9a11d252dc47f091a3622527cd0b1a2e11f46864a458da21c2a51ecd530cb235523eac7d506122b0a515c33f02fe0e0a4cecb1713960c1456d49998d260f524c8c9911b9a31c41ef8dd2932326441f983dd18d1264663383e71b8d192e32586470a7525962508dae920308f429982a291cf30e4052812300e916662cc870a91cb13044c148e38a66193a470c01b02451b3e36186cf0e15214e42981be91af0d944d944a580aa1292451c8a311ae3bcc32e8ee691af196c32f8eea91a3170c5a948cf97ae)) (q (ReplayFast.packedGroup 6 0x2a7e31a8fa7153d10c62188d711b2e10bc6c844319cda3c642188f489cdb10d42198f129cd71aa446745bb8dfe1bdc2dd4e69960220ee2f483e7107528c639d821a93db27b41b0835f1461390e6948e3f0a8e3902694c5450a8214fc72141698a8e05a2643c2531a4d2c067818d29190d16a62d48b009a5334a47814d2183e6426c6904d45837e3c9c6ca41a5848a3512068c1a501a138ae1228e6a9c13109462c415582aa056246cccbf0a050286009802111b202826b5c0a7007235aa6ebc6871bad36de05780b5122532065cc8c80935736ac70648eb922a23ec486891b1232397447544d38b1e134c34348e991d225a24cbc997135515c62b88212827f072c09f80d0982338ac7044bab80fe2eaa562c03f182123660a680f6910b236444247d38fa607f2428cac510a136560408db689670c2c25941618bba05825f3c72517cd35363899132846b02fc11a4275836a09d246ec013050e2372020c71b008131ae0e68d4c972b42bc63548858c862e52441c1e511051eee0f488848e0f0c143dd443d8e0e10f223ac30308e9361673582431ab52f7e5ef8596958b0c2c5624a0786a6281a688cd111b2a12046c24e65a1fa31ea731c2090cf1398610b8e0f0511397e6fe870a9c933afc7594d579aae3e1270fca5f13c63e1453c897d16aa29c26a3c08f1229052e0a58d4685c30b843854bb7976e383a6e9c6cd0d82134c3ba4ccb95da23848bd4cc384362d0610482888c631c7c27e863095db207c576917a8d2b08245f4434d8d2a0d3259fcccb1f9d2cae59f8cc2920f241c22d844f1681241e59c8455165523ce4798906967f0fd41fb8cc48887111422185dd07ad25564aa845b089e2cfa4aac95d089a25525f5c9511ba52ca622a8b288a8739242a18e230a82387a4a9c457089611644a94b858c7204445f5419383a2064a093c12703dd2a7e54f8b849c8f1c7c8014ca7917a391a1eec3dd194d1dbe3b783eb07da340a4a8c95112ae113c59e4d5d820e357272ac2a922c536e62848db898bb00ac01a8c5c9c9b196430e4e11893611ba456c1b5035e064a1f4c3e91c211dbe66a83f91e35192606088ac88d7013c22341bd9e4e46620acc1590edd05861e6864882ab11ac7f0816102a903be30781bd179e136407743e987ee0fa41fa8cd08f1b0d5c3c64e4b87d60fb46724b7b89362dea3fac68f0fe939262a1854f0a8a3c6a723c4c507a538ce3058fe69c57448478384791e3538267a58f1308fa3ce2665d0ff199611e466a46f385521bcc23b481f8b22207a379c6f321b5375e349853a9ad7060c42d4a5b9f9a334c21a8c4a868b38cc7f48dd908fa3732170c59b068a0b848cc4a4f949e296c6b58d74837b06d40de8bce9aaf355c6eb8a0e9bf3197432f8d989bdf16a43104d51917a06fc04a80c100412e660088b98973f30ec60048678d36021480f429d853a2e7c6f78729050e004c2da85b71172354443391609bdf1ca45cf8be7050e0a742f88def0aae086a6f7cbd91062004c2e085911bf12f9e3208be691af235c704896891af0d7c46b4b9f9bde0a742f8821b0aae0a146978729050e004c2da8b9f1a6937be14e85f10436155c143801310622f642e085911bde37e66fc83d1154d37be1428d2f050e2fa469ac13108b223b2059c65b0a8202ca5cfcb9f0c961b0471582fe956f297c4be89e314f629c477b8a7893330c2455b44d38942193a14ec729053a134c262899889a71ca426985f4933322bc4228d35224a2a9a45bc8b71332315c1f78c4a93330fc41fd8d70853b391c10d82851a5e1ca42fa85631a6a266414e80151bde360a1c8c3d307222f9a723c729050e34d40fe8998873b1a041ce44bd897e12f44df48c7919e231c12286689c3318fc70c48e7814e029400a88e69c8b0b1c10d4df9888a37e406283d699bb262c66e8a6c95ab2c3c56a83051381243e48788ea9c7b297c1828a409c130d844b9490fa1be243a679cc7719e537b62198cce9ac302342cbc59713ee25a41848a169a6701fc2074999915e2a9c422899897bf0d941af886e95db01fc0df485f90be1aec3498d60954b2a9410f8aec95af2f7c1c1429d850e004c09881f905f60a74424441f9a66107c2178ad69a673ac476284191d7127be4f78ded1a65268670489b306b6268220fcead083e3aa271dc2cf21560b5a71bc057110d1ece00683d68b17152c2c5431386261ecc0f94e31937a241e47884551369024e71880930122241a718ca1d011a2512714c71f0db2143a6fac1d5220936be39490148ae744f42b94d23919e093c4304b53874e08e438546b99bea348c1258e30846b08d413c43959b5e0e5435c457397d20f445a9857305fd383e2f08e0e9c3319041eb4e119c2233d41f58ccc9c230fe41f68f0c9bef0bec25282f8925737dc495824f048a39b26fbcdf71c6d32161fc8c849c1f031c13c4e0986c20d4c4d3464f8e161a4c3274dff801a4532695c64b05f5232669588c91bfd37b6124824f1bd9326e2d289d893df326c70443a5874e0e9411c89ef1d823d7438582f71801382e79382a29ab301e405448b38b4a1c444594a3d947a3562701c0791bfb09bc7b94df79bee09247074df990da11026f9c24d1b2d327e6c58c9f1e8537467f68ef09b2735c470f82511e312ebe789822b1c75212e6e883d6908f211c5d7884a9adf364c8c08f15085a) (ReplayFast.packedGroup 6 0x197c32e8e409137226c64c46dda02e17ac36e8c86913b050c7c9484b831a2db21c9c72522820e4c7e39003181e136c39d884b17120cf45cd488b86f221c68138d2e90d721ac14388fb08b2278a435c9eb08ae278a36ec24f202d1a2e45b8ed50dba0934123868b07f637ea432d0691cbd21766848d15048a341a244c48914d1049e2a7812689130a1c8b88a48885f1224217806c8a2713fc28944418882111c0dc8aec8fdf085414e45ab894616aa3a0c2bb1ca911ae554846b04251386148906509c113960d584e48893222c22481b5035e06e487d8bc282c3058434646f382c20eca2b3c56719d51b765868ed48da32824345ce65049a357a2f1cbb5149915be6ff83d4812b0c9404a435588a20d5204ac56f003e0a1c15d8ed70c6a066404a90bf1bfe20641bc83d5154d02562b7827d0c6a007c15f82a90576025468e897507b102562b78635003e0aec19082a912ea178c274898d012a1ce470f8d8302ee107204ac635156e07541bc8d83081a14ac04a8aa68bc70c8415d86e3156e26346b7459b950e15f45444199839a066408281070fdd15be00f88a10ade01bc01c88571df6152404e85c3098d15be15d801e88c72cc426189b6869b09845ab402380f2414200fc01f0a02007c5bb82190046007c1a6846301360c9418b8287051a391c6e984cba0262a9a231c2a506420c9418b86e309d2069c3458a2d06f2004400d829f0b36102c68e8e1f0786360a1a6c01f16ee0864011801f069a026c1528325062e391c38f90550c1a374c553434d854a0c5c0ea868b01a63c9a091d11510d60d3200fc023054a007c09183e903d30f0c81386351151048e00f90990df20c940f48ed706f2048a1e4c9ed16460d9450b412382460fa20f4d0990df62b240ea90e707d22d8c7a88d791f8e2e3200fc02306420c9418b821904fa085c15281d5003e336c152801f03aa0a1c25781e90606034c04f8f27151e132c45e8d950302053c1518527078a1bcc2318d5308ae0f22265c1e903aa027c53684c687930a1c4328a92803f0a1c2df82a5003e28b41bc80b7017215bc1ea852b047634741e48379099515be45f8a2d016e2a9c5e382870b7e0de468e83c9981a281200fc0d30ade0a9487383c9183e3c8c04381d506060a1c00f8bf10152414401e8d5312c628144f487150afa1d043a8849b068a376a00fc2a507aa076442e852d1b2a007c28186f310e115be15288bf09962fc4054803d21a9132e15281d921a912de8608ee104a2321211cc50701571bb44c140778bd20fe458040458ade02aa021c04307f2132a021cf2d07c6340a011c07707d2086403b802304fa0b5402286d90abe12dc021837707021b4436c84e906420c9418b81d5034e0de45168239016e102c6c183431c3d12de362809b148a0ddc1c086d10db22c0c85e809b064a0c5c0d384b7181e3f1c250864f09e314cc7d144b7864a3eb42cf8979098d011610c8077004609f416a8321064a0c5c0228043050e16fc2748351060607542848379145a02dc11c88d916d242242058d8308c60d0c52886dd14f62bc452f42398c6a3b5c0f38239173e13c4399852b0a661c2c44e88a4808b0644284838301aa238c281886702b6127c0224077804608641908325062e178c5bb82d500ee3b5c84c83790df2048e0ec84ab096e273a03bc0d301aa00f403b819116063c8c60f89e70246284437b90988bc7008c13e82190bc60b524f3c03d00ee215a471c0d30322238c46c45e3895e0c84192831706060a1c81383c320260f0413084c7001e0de429285e303b208ec73489e7148a12745ab49e7850e1b746068865850e2a1c5348a49130e2a5431c81c90c3643ba011ce47004516ae02a812288c72ccc5388b09165e2ab488c8af881c745e45df40239676086416a802301c6010c31a8ed703aa2b2454f886509362292071c02316760de40ec40239676085c10c82d506420c948138087050e16fc8018ac90df633845d6817f145600340118383197e0ca40718fc71f4614ac1eb8493093611dc4f3876f163e21e45d0824508c61de2071cd8107a6124c24d84771d0a1dbc58f8e7110f216ac12280e31e79338642b8c018946131a59dce4704fa086419082d521ce2f3431a8ed7154e075480186f717fe2f145cf4aef96020fec2f446dda2ee29e2345c71f0d161b72573d08b1676169459b48e38472238c6004a7593c629c42768a7491c723846fe88e30475284644c85c300f22ffa502cce114d10d561aa8ae7140a0d4c5084ae786b20d7c5774a6d813a22642e18ae68cff127c33f4223844629b2716cc45085a32b2432cfb31c5a1cca3f7c18f10ca3d5a1e3cc3b078e462a26fc69307ad06de1c387190fdd020e04184df036d100e03584028b371c7c36e859b0d223d82022c087204e011442b46658afa1992746c46f05a53a165438a7d88a229f273ed1851f052a1640185b090e321c44f3ca8b14c62a145de89e694a72f9478c40e387d63f5c07145518aa23ec251ac1e500ae0082253c4a7174e21b21a6c06f069914fe2ab846681c714fc7498e511e1215a407149e584a631ea480c5570b79137e26f840e86ab29844f2835514a50d0e2f48a3507e62c02040c0811e4e0d0c480453f8a7e150478e4e778482093c73b4e719ce232ac1f58ca49ce30fe41f68e909cdf3c641fc8cd29cdb1cec13c8e0f1f71))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf430647db8dfa2f3a3e9c6fd1acd1e6e37e8a4480eb1bf403a47758dfa3d4a385c6fd0fa51a4e37e88568d0f1bf445e466f8dfa1a4a099c6fd0265191e37e866e8c8b1bf434344dd8dfa13720b1c6fd02c5189637e87748c171bf45fc46018dfa462a1ecc6fd23310ed637e8644867f1bf430542f38dfa44e2171c6fd2249079e37e8f6c837f1bf441c40e58dfa039208fc6fd0e1503c637e81be81cf30441fc8b3e80b31bf445240538dfa01e417180590f56086c3d482370a56039c179821300a603c40a787d281e31ea42958efb023e03c416640e78f5214ac03c82370fce37f419f836f06ea047c8a0879b076a06b40dc80e6823f1bf41098e7301aa1f6a02cc215056a00ec163811f15a601e40f3827d01a608dc1ec81b300b1047e1718601056a18941638ad300f209f406987a9046e0f64828852b17da047c1e846018dfa01e46fe82e30cde1f9c13e8ad285c701e468c8f7f13be08ec3d581f7058e0b8c0a786008bbb0b1482342239402088a085c25f0c861c940ea8aff017a0e4c2218bf320061c042ec85dd174e11b4085864710d901860e48060932f1d843708b65044721ac52e822291d32aec7358860916707046034859988633da42ac28b0c2e0512428c30b19b11d7e0e289a88e9b189c316853a8cbf117422889428c5f071c3af42d584a63eea113c033044d05160a282d48c57370c1fc8c648bf3181c55440958dfa0252179c06f0c862e244ee88f7042218ac3128a8281cf1bf47a98217037e035c85e885901ce1f9c5be80790a56149429988831ce6027c17982f71cf61c2c2fc871f10a917e636587250c5d034602f875b0e9a034483543ab937626f44b588f11166270206ec5f9090203741d540938126197c435448392b6255c2d1894485730ae42418e04907f196c38246fd8dfa0f0c41f4709a0a62a6a37ec851107e1c2437e90130be9214641f803d1f4e42ca424c851132e27120e1c1c3201623a241fc83f1f2e2de241fc3ed107d03fe06d80fe8d47154c35188490cdd2a2624d90e094db29b412782411b7529b66d482491b391fce3f990b88fef0e2c31c87f694cb00ec6ac4a518936131a526d0cd19a128ae7768f4b0d523d22508c02d004e00d462549e5949e059c6bd8dc493a7071487549ab87f2258e1f68d708623438c1fc831091df01cc8b18fd8845f1e243d085fb045d188601d8fd2890f151c24386a70c41227601d80a88fe71fcc1278e2a8fe737c41248e0c871f3b041c747e39882279464542698b9209a23c1c3250cf5187e21685658aca4334693456585ca10a46c885651b0e05266c683c5001e00440a445658aca305c6cc4565931a344c01984291b22152c0f582e50b42187c24084c900e62c043f987810efe1d4c3fe8f7b0aca43c2239c47321e10b9617290271139187e2a385f9090211943f187df0f0620546f787f2854f1dfc3fe8781006617e4153861e913b10b4696401d803a2842431c4ed113906c60d88d6a8b530d942d446478c8e3fe242cc1b110c5176e38f88ee82a7054c42c40f181e2365211ac5db04690e3e1c78b529133073444c42218612088242fc5411c991c7638e885e91af235c4b149278e4a075481248ef8d1e249a207c3251ad910262078bab0811070e0e081c3038a23ba202c4051a2e31fa4d0c9a11d6a0f8c65b49a187c20fe465948379a2220dc382847b1b1120de23c848b1a1920b623c8c6c901315541f4459384fa41d42c98c3b1459200660d8fc48b0f161c4d583eb048d161e2c38dab048209341f58d408b0f44241f58d84882b1c4440442479a4e37ec1239108862331c41f58c66847f161c20a823f06223dac22e88008f770fdc1fa8cb68e871d0c38c871316711d0e5858711161d1c1663a83f91bd11bce26291268acf159c79c83e71e4119fe37989788ceb3a4478d8b8f1b990586143801302c118567458d990486390202cc059106d181e7c187bb17d10be6303867e80a31cec70780511cd909e664082790a910afe41689d2823b047417c4279857e0b147e282bf04f21d0c1444279807209e4052447d88fa3924763447d8c2a3aec23e8eac8c2b3afc23c8eaa8baf2b7c1828b1a8597268433a42798026224403c82cb0e0209e2165c079002622441658279842a09e2165c079002a060c0d8817b002622440df82b3057e0b2c38286fb04e6175c89582fb1aba07e424f86151151285e0c58efa83631bf40d88e130a2920b65a6830915c91eae135821a8b6316c410d47219e123c742408dce83a71c840e983a88cab012c2d287150b920d6c34287ab0caa3b42404c5c90b4a2b023d5c6850e2a1eac404882d0bde196c3584a118a76177c11a4a098cda131a30fc5f90c3d27f680983e888d71cec83d846a93db06347e149eb800a2f823f7c643158d06ee2bb805703760f5a3c5c2190fdd1d0e10a85b1a19a0a72200cba30db2412a1aecf8d14ca1dec28d90c480d301a43c587431006100404c835d0b611226143848893cf279c6818cd507de33e24f3c9e707e20fcc7a249e79e360fec78849e392f2137a4c1c1d9227a0a7220cc41913f91ece1e083c30a461eca372c93908ba2c2a20cc0971cee1b94120824f083239fa47dc629098d082e105828891c70a2446cc271043522a60f18289042a3792452c67f037d228643d86da822b00bc08a88428cbf351c53842b98572) (q (ReplayFast.packedGroup 6 0x23b422e879e804f009c16d812b01b6040214fcb990b5e19e2080c1010e9e0a463c287a1171641b20d4c14103521ef419b42818ff22a9c1a683c30782363426c80110a4e139a12ccd830015083e2a58251022906861788570823b318c1fc8dc080630ddc44b402b806200ac01b8c4081cb00e40728a3482330054405410f950225fc1858a60821b2fa410886068207264c185899881a3269457a40b19376045c4dc40898aae14fc454404b841e0472020c141043e1bba016c00b12fa26a4389875f0b4a0d940208fdf011a00b447840418d3e17942df897d0b4a002c4d48b670f8e1e441b281eb005a23c405383ab011a115412c8d65136a0a2410e8383018e178465f8ef90d3630cc707907d053e02c4105813117ce19ec6b4850b107100b64be85a500161d7c4d48365005a40c43aa89bb0e262d9c3e38807214e268c0ad86b70c2e1a040ea89b70c3626fc392832504be1f6c44f8c0f08a226d2016c4f9136d0086145833480170a04507896b0082002c50f84b31439002e0108729023227e43268287120601041408a0f12d6114c50d85d5023e1a04185871703920e843e684c301a21f243ac900d005a41ac087810d0342033441087c5070e21cc43b827f10d627cc044800b0e5e1e1c02586f10b96173433386630af61dcc30c810280971e5c025882280430a04507804112d60c2c38b81c907421f2441084c3023227e4326887514421174332890312e2185c0ea80bd012a28b47c18aff17e222f4010803d1a5d0a068aa828522b504664b580410612046451084c30c7215f461388270f9e30645078bb522a90466020811107160a1c4818291038e13843ab828b0f2e046437587170e1e283c512828113e621ac05782670dea087410f813d226a280a08cc041050e240c2618b87050a283a085c8950b6a16dc29686a31b8d0106511810b050e240c020845314350106020872513fa2112020c2871206114c50d85d500821c9442281190cd6457c2e041198e4a25ac143890300be13142298a1b108a404c2ea8a1d0082046446680171bfe271487a40c5888a03144624119850e240c2298a1b10622112020c28712061c9443a8041098a28742298a1b0baa21142da85b72026224c31281330fea1aec073404192d6287425f8875008238e460b83e8808330b42da85b70081042e511896b1442455c50781c922ba042c181831f183227e43e481110eb21fa412f8a1f0972406c1f18138821720cc085828b12d628848ab8a0f023227e4182888a8233124c0ea87251a762e6c08c873b08a2286c5a2851508da0d32085c96b1442455c5078b8d060a27e43d6887516be042c4b84b8d94421eb4445c88b12e11eb64b59157141e0c0c18f8c1913f21f243d690611067097c50f480d8e222034419916e96fb0df48b24b7b850e27ec4b7830514292de600a8e368a6f3eac29b43ef96f20fc41f78d0096f33c641fd8cd2969b3164620824f189112f62a7884f03e600a462f8c7288c712f423148a1825a3f4239ac77f0a3e1cd240dc02921691f7e0c48fd28a9b0b4c1ba83d888cb00cc232447b88f211ec3824465909e1e043a987790fbe206c23284f31ef508ae219822a877f15341df464f8942193a11bc26d046d177e6078b4c86e309741b885de85cf167c429404b80960b9a317c04b0c5d1fde02587f68ee3012c5fa473f80961dc20d4c04b03511bd6025873e8d97012c37a46bf8d961afc08f47238e36228233fcb511979188e192887e8a430a1c009867f064a148431185b50d471aec3514521850e1c8c29080a68e4719fc2a987230cd6170632285c096db0c9410d4b638c0a04ca33fd0550cfe09fc3918287042e07f45fe467f8cfe0c9443d467f8f160a1c09980a7043619b429044db8a12142c3ed44d79c36191c861419589fe05440e881948767136402c42f790a619fc26d83b309ae15dc17b42a78a9e0a9a3bbc4c50e4a232a2b5c28713c22d7405342e78e7e1ddc173856a889302f444c902c85ef08a422442f185ee0bc414e45758aea30f25abccb9085a311a5a9c64b02652d3683d82888ff32a9c1a687f907850d361a68aa682ef1c040bb844496772cec1e882e3029e3f2259dc68707a52ab630b82ea92432abc490845915592abe13e8aae940f0e5c52a835f140d2abe1438aaf08ae2ab2591c0130512177c4694b1b84e60a22586d0cd04352c2e5a88d6111d9092e42e824b04a23672416c7f11a411bf66f38da704a2344a19ac141066912b67e58705105a31ba0b1c16309591b5636a8ac68d471bf43514b038dfa382a17cc6fd05f119fe37e867e95e31bf466b41618dfa0582425c6fd10952bb637e8f688c671bf431949e38dfa278a572c6fd194d0e9637e83a490cb1bf4432401f8dfa007a0ccc6fd0331110637e844089bf1bf426f44498dfa11221e3c6fd078d020637e808095bf1bf46eb44d38dfa134a563c6fd1a852ade37e8d4491cf1bf44734a9f8dfa332a54dc6fd1ba50b8637e82e081df1bf40774a838dfa38ca52ec6fd1b71291637e8b7a93bf1bf47ab41bd8dfa06f238ec6fd0e39062637e818890b71bf442d49dd8dfa3542327c6fd0c9d271637e8bd692f31bf45d848bd8dfa3c9a44cc6fd113116ee37e85ba914b1bf47c445998dfa166242bc6fd1b951b1e37e86c68d1b1bf434646cf8dfa1b3a429c6fd12f120e637e88528c1b) (ReplayFast.packedGroup 6 0x180c5b140cb85e60eda058cae714f100b65b3836320861412010c1cb137a008414180b0804300844e081cb137a25f42d289b70e2226a40168361019626fc231861b0afa203441086610dda1bc410086b08197074401089c112fa0d840e589bd0b4a26dc38887250a2a145c5b484e9098a26ec4dc84610eaa066c3734021804213a472381cb016226f2010c1cb137a0084058c45d11e10086280800b0042050c0d389ba804325f406589a9039626f4280800b16de1f343b5835f0ebe1c7c0b980f9004212bc84c4021813625f406589a9039626f4280800b16de1f143db87c910420d7c38f81dd0162391c12f89bf09a22654326811f0f361a0434881450042268a058c09b137225f406589a9039626f4280800b16de1f343e187c90fd21c7c4db9099034e131c4dd80b110c62654340914083bb1404005897d019626a40e589bd16de1f2c40787c9104218a44df86170e32118c2be87490cc2134433289b90de2265418181470bde30940ee86950dba42f469240cb83960c844be828311e226f47e2835106e609ec4d1898f0196450c4dd41cb850a0a1c4788413136a09fc4c780af0e7a404c3c5897d0afe26a419c89bf0e2e072c22a80a720ae10046a944558b0e0d444d590108397104c4da873d20261e2c4be827f0afe168414388f11352072c043808d0b0e002c1a890570a022d7427489c10eaa26ea209c28708a623c219cc28711e20ce422989b486731cf413f828711e20ce422989b50a42404c3c5857f12fa2c7c43c824312c6315a19cc28711e2114c4da852120260fac1fc857f0f1625f46258b1f048621e20c2c27f030a16c481390cd050a104c1309013078626341e08c17098e003429182131cfa176c0ca8c1c830b4334394828504fe104c1438261202617d42b185171ffe0f042e881ad014e156425584b10a16211c69f81850671104e80985b10e7a44f21f3c5e9186604ac12542618a7e305c0b484c510f60a0429f84c5078600441e085271fc2305c39286770c8621ec44f8261204e43344c6816920260f9c22a856b0ace0b5c209854d09c629d21f3ce251c5e0f9c641456b84a235dc6c383e718a114fe60b867a8a17297c53c8a7314e212cc4be44e78932412a272cb4d0fc609441268cc689c3006c03c86788933074c723438d8e1e186c1c6449397b62e6a21fc725185110ee37f82af05f90dfe48d898b152a178c54b402b87c23132012c02b02ca31f40128d1e80831e5c3db804080b315ac2df89e122ce16fc361828d217e3e944f0840108760dfc21f8493036606b402c84e289273e9421f89e1114a069c053437f8bbe303c1bf80a688773e948a58bb3087622943678f230931110632f8b2708a6252a1aec7170e2a29a2123d109048e09041268d408477152c1ae41858ac622bc7af91751cce08ec0c28974879337441718df31c7d0b8e1278c86822b057c08a422b84a208aa085c3c914a900660068019002e3c8c3994101835a06e47ad8af081231104048881909c214040e986d900de1b3436086d307d22a9c337810b1bfe3f1424985b70201042e89f8dff11990246171810a811f023c048886a821713840e984410db201bc272810b1a691396270850103a6029c22086d90d9a1b4c85f828d0512139489f8b0b05ae433410a853f01122c4c7078f7489cb074c809910f051214fc0288aa688831b6403786c1088216dc2da8b528883074c1718cc30aae085429f81f71baa0a2414d867885c71b647e241d38da61b3427086d903a6026c171844109ca44fc14385bd0b2218c47e38b950ff1139614384718f3e115c0984441813618945bb828708e2460a171c55703aa2ddc36986d90c62026c31281d3050e138417184c70942193422082f10f3d0b8e80985930db2354c17144e1a02634ba171c6d30db2227c31286410e361b048a084e103aa18c454f90131f8e0b8c1ed44e18da61b6444f86250c821c6c360914103a6122436c86d303aa18c454f8fc7181901d605488e100e9120e0bb87da88e316fc32186c70fdd00d601b8c5c806700d40198ba487671c5c3898b4e8497092c42e8da9048636ea064c9d500be2572021c169182e0f0c1a683c12026010c00885250a4e342c7f08471093e032439e86f30bb60ecc241861b09c2116422b895c89c321a422e8b368907120c206c45d08b22cba1d9c3b310d2117459c43b388b2115c4af40c980223f8424f8471001e103437985db01922fac840861b120e257c22b894e8193004423888af1b5e0324270850b07651386272903489bf027440288a489b31bec469447b88f63cfc2458dd888ab3c9479e83e719dd10de3e9818710b505a621b816904c2404c22a449389be1284099828d15bd10de24d87b2847f025410d4169878600341e0852307ae126c866898d204e3d3c1308c17092605a48668261078600341e0852307ae126c24984a103b210dc007853d131a409c7a784d90c3e361c6768251033a08fc7408f2f010a09bc52e44d9886e0fe46288251047e338c21d8a5c8927320c1fc8e2e82d3124c6c38dd91e7233b479f8251019e05a2249c3f90bd631446758cf104a210b42c5446d99de31cc682846519f9115679e83f919dd0f265038a1287570f244f443878e3e1b4c28741038e3e16fa068c10301a10cde71888f31386113c47a43358faa0bea18fc03d22910bc622888488203))) (q (q (ReplayFast.packedGroup 6 0x17240e785bf209a0fe42be83eb09a2334a065c093165e114459281d51f6623540498b2f08a22c9455785c922a22c2401081c91ffa1f143cb8267043a09a40fd8a71043e2be40ea902717e2032c09f8f2303c2086a09fc375029e2a3c34388608197307c1ba8152818b1a5c049c287128a2354010805f038e0a145848453164a09fc2ea873d0afe24842d09013015e29c43c58aa7018a2cc423187170ece0c2c5c38b2d027e2b3c1e6808701261934346858720ae04cc599835109d20e72062c287128a114c592873d20262a9c3c58a710e5209fc49080af0afe17541428b090042017c46a85210b0e0d441918b3310621c4c06280cb20221644175809307ae3d640e8868687a7179c35086ca877b131461142478da20fe4123438d989e0e0a1abc35707ba32aa1abc3df07e63a52148c2db05221ec2191c5b70b6a224c367431982221dc218ac1b11fdd0bfe8bf8367214a3732168c091209509de8708e8c834b232412881a48473152c87c42119aaa088a0b8c6d31c8d05760ea873282a30f441e9852d228904d600b815d0d0d04862b28d96822f15747fd40ab9c12312a047ca7702a200b653b8a87011e0ef40b88a69022e13dc4c380fd01562a3425a8325005a2924244863b023a207424b898d152a11845ce8eac805b29dc543808f077a09f40168b5f152900b60b88a6914ee045c54384f7130e03f40558a8d096a2d9c01687c90f8a05043f287b714b212442b3845e811f2a4c4c38a8701562a342598a690c6e045c07e84b50382044c0478497026a11843ad8a91104a23948a18a94811f261c54380ab151a12cc5348a77022e13dc0e0815f060604847e2891706a20df41b7808f152a0e3452c4121930e0c2c0904117822e29a40b8ca770506054622c8916822f2a1c43581170a022a540a88a930606261c1828a4902ae29641ab871303920e7c3e687c301562a3439284eb16d22a420abc37517120a6470b82111eaa1a644424117930e07244358a7701562a340898157152a1c4c08b83a10f921f343e387e50f86201c5438db509ea1c2407c817114b20dd48b68a910d061184357848f099905c6342878c82af140443541178c2e261c0e48151152621ac0558a8d02261c4c1d087c90f9a1fa43e18157150e36d427484ff0e122a4407c8481099e045c52c8a4906320b420abc151152621ac0e8822482a302ac546898702ae21ac0a8872b060644aa0a8c86b02e213fc1bd815082e321ac2808a95152205c430d8a8682e321ac3958ef51492140454a870f01562a344c384bb211a20943f58117150d055e53484b3150d02ae055898682430a0c53440ab824202ac395850102ae13140b88a87152a2a4c30d870f097e071c02f82391dea292211cc3091709055e7da80ab94d207240908501152a2a1c055835714b2055c549830b0982186c8778639186a29220abc12103a2131488940ab8242140454a871303920e7c3e487c71042201c0ab823901562a4c392851315222ab45dc40ab8616141c26080aa8473055c0908501152a1c4c0e4839f0f8e201c3e48821095e1314549830b0471055e0908501152a13d453b412190d6048454a815714d209dc5248305150e12fc40e427784ee2a4c0908a9510d6055c5348b670f8e201c3e287b70f9a1dac54387d109f109de0908a9510d6055c5348ef7150d055e0908a9510d60bfc7e2835106de29640a082771492055c3de876b0a0a2a1a13bc86b05fe3f141b78a590282048454a868506a2070413b8a930eee2a1c1418617059203f42828e15122e14d408e876305b61bac13d8797104628e213bc121152a09dc43542ff82422a5443583150646292454982779cba2a1a0b8c283122d055e2b38f828243048431482ea82432a1c549886b01fa13040908a49061215ec3ac87c913a61ee453441218e3e2a4c2b8886b02ae2df4534817109da0484548417198c22d520abc69118163024374811f02ae09da090c12110d61c7c2b8868f1b7e047c52c85c50136245c18b869505fe28e40fd88230f3a1dac0b884f714ed05c64358141011e05c22bdc309116515c6435864d0c822924549811106121ee453489d30f921d6429c8a868ad73f6c0d88be289f321ac54a84f914d21c4c50281c514b20e0c3428bcb16d61acc07c88548acf0a2c14c8b6b14b1117e22f846110ce2a42047c08f011a29da2a4c0a7082114fe4ea8c9b1311138e271865b1a0204ac6f344e38e0a04ac68240b1a11602c20e7c0e31516168c538419784f624820a8cfc5039e054445881b1032d138637082bd0bb5136603c88648373296c27041278cb2049a0d8c549036206340c184c70ce614520d8c18d0372027482b818d1f8606c20dcc18b00de05ec01c85c30e1635fa0d8c18d030600e40d88b930372136428a44e198aa37b467e44d39efe0512268c261166111d67668475196912ae866878a83ff07cc0ff8b8e88f329dc22e891085c70b8c7f6420f8842083a232c47908c911f631f867c874b09ac1d240838b32020a1d9c00f09c108de38c83b280fb01f411b400d801a2de201bc037103511560e0875e882707244284081836a02021e3c2c5058e1c121c8c1870c6501a6124806886e70f1c07843398a66134a0ccc19917210be6392839085e706e417c408183560202100c13108f9072e0e5838283bb11dc55741cb867a0b4a0b9d0c31a9e) (ReplayFast.packedGroup 6 0x1c4c140579092114c4764047800e16c410a83230e7612842bb8bb3008e001c13f85f3050a0b74099857f1552191429385550aa6015c04181cb172e0ba2041c2ef00af15dc5d98057050e004c21d8083228e06d40608d7f0421020e2bb8bb30e7612842ea914b010608444ef90568423084486a42e996d21a72023c323000e05a419985d5053a011c1744333864605a4003829d064616dc4b28a5702650c8e00383230e760a7400383230e762c32191c323000e16c2191c80905b90bee3dd8cb485d309fc55442dd8aee001c2f885f304fe17e2149cb1515b20c144e342398a9e08e2134c61105d1099e3b7848d0621098e143802d06f23032113c2271b060de41f4822f954e15cc0ea8d2f026218d4572422780b64352110c287181a00b2102c219068507fe2d28024838f008407e800a8347085417d41978e320d74535414d81860534078405d850601720bec1eb043504be2c4812e82c30e6c3e488211841056644f913f1505055e04380cf0bd102c62be80b082970c144ff413f8b76154c26b412f848208ba089c03703e1040e13782e081c700f405240e1825e222206fc54b0bed032e63e824f19a502b605384e4811729b4315403380663682030cfc30dae3f1202ec05d004a28cc1b7840d12b624544988fc309d210540cb405d83ae1cda012c093004a11644ab405b857a0252012c06104be00944e58283162e02b45a58713168612e4089870901f207241d087c90eb2403c02d805d00c2024c39287c70f221f343b588db11be0c9404785bf01c613bc1b08ea3168e022c5148b830329022e1b080f9039213ec2d4808b01f61e543a2821d0e5a1de425e406185062c5c4e58b4900c21d9c5a140619396304c5a480ad16960a0c58b8713039200941d087c90eb220840658adb17ee0fe403040cb815a2d2c1418b170e2600944e581c907421f143cb8aaf016a07ec7bc8b3d06f2085c43840b5862e2fa2012c02505062c5a012c397004902b638f81d501361404049844b1c8e2ddc0d38b3d181e3f1c05a837917e218847d189790a66128421e84a5015a131c47d873b1b9102d605e81d510960de2056c4a1141100964ce89cb06062abc1418b17005a07241858b49015a02d45148025167a032c5af8b4a8197353446187c515fa1e5c14c8f7903f62e6a05ac9cb06162d240e4830302ae140457e8b4b06a6087c6a687c50f2e1edc131833303f60a2c5cd40ad93960a0c58b830b169207240168aaf0606068c05a8b3d004a28a40ab850115fa2d2c1a9821f0d0a41e46a64025805a0a0c58b864315fe272c0e48aaf11ba2d7c2538b4b1a9a1f143db903715fa30941c94007a0260fa419284c7202608640568007057a150c200802505760a9406f80cb0652071a065c58f000e02b436c80cb0fb22d745ec869c81bf404c06585f30be20c5c09983b50c9e2a9a056c007019617c42f98287002602b419280df0b6a16dc361813e81bf0c9400380cb202617c42f982190daa415c15d87d9054a0ca42a18879006e07cc3bc87a10ede39c45c78310815b3d7c0654007862e02b400380cb20260a1c0098aa707d2037c08281070b56074482b883102fa277206fc0cb202603843b7831707d217c42f98325154e0ce410c8879015a001c0af8287062218340a28037109e1de43c087890ea63dec0e88b5d0c2620c40a580df18723e8c58f8d5305460ca47ea8e4b1df9038606585f10be60c940568ac681bf032c13f857f1a7902b62808007815a001c06585f120262a9c38e83e9050e029c10b85f304320c9418b860d028a131c54d86310c2605840ac40ad800e032c2f89013154e1c7486a85b70b6a09fc2f98285050e004c4ba8dff0552278c61b86310d82355c8bd8548800f032c8098287050a070c10c830303fe03e40818aa710f20fa486a84af1df60b0c11188d7004a150c3b7832505520ca40f983ab1ce21de42fd87850f420a5c149800701c2037c1c582210ee202b48a3856f0ac208146db80af0b39040e065827f010a07fc809828521aa088c154810283ff07fc0658287014e404c2f885f3050a08641118aa710f20fa4188832506522b1c26383ab1bba150c3b7849b0c36293c4f2824d044d07fe80990d482a3126c0a841cf914e2aec4c8848d0916223c55d8c2b1321071e3b78879062207fc738417186ea15aa0a9c50d01e1032e0a985530b7e032c318850102e2029c2aa83210aae14f42918217051209745db90d517d6071c2b78aa6838f0514309802521ea36b41a28a4f1b4615a402482dc82ab116422040cb838e054c2df86d90d8614040b880a70aaa154c29383a30bc2032c17582bb02aa2eec0ac40cb82a616fc36c855502e2071c1d185e10196140405385530576131c0ac849b154d056623b81590822024a0e3c1530b7e1b6406585550d9e19b426384a1154d05c60a985530129054e0a981c702e216fa0e3c09502a7119c85f828d20260c847308b231eea2a9a09fc853098d040e3b0881f068d032e7af81030a1d031638d8af28127024c06289448127454458480210392024c597871901960c0c1d087c910420c9418b8b31180a2b3a065d1511612032c538910106c2140459940cb8196068c8a88b09004207240498b2f1ffa1f343b58451164a075409f85011c8e002c2748175010e3eca09fd151161200840e48093165e3ff43e5880f155e)) (q (ReplayFast.packedGroup 6 0x21e1bc8247044101d60ea82171f8a18d43ba8df5145a0a1c1098275134201d41b385751a3901d651682750c6a07543ba8df504263f141bc8ed703320a1c047886b16a215d443f825f08a2342c45f89970ea2377466e8a4314fe29842f3863b036d018e56282d6809709f404380d5075200ec031804b03c6026c1bb838103f242f4723871f1fa61b141738074810f0754043409d99a237347488e4f0256051a043c6351dae012c1d481e301ae02e405b828304320b1416382ad01360ddc0f081f900fa03dc043829107bd021e38d88b90e4621ec89f833f1585018e10c8215045e0ea406981e30076137c1568d59015201ec0fc83348097012c51682c70096104410c828307520d4405c80bb03f207dc148887b00c62b5c04283c5044d018e8668283009602ec2088ed7058a0ab431a80b70172078407b8bcd08020dd4091821902ba02f41d484e900c643a46c14063850e008456a8e3d11362a941828ab915321054568404b855a00ec06981e30506012c194838309be064406a841100c608945a8406383c60a0c163803b01a60354162804b06520e0c0c8817f081a027403181e703ba097410f8bdd163d018e2068aa680970354069803b08220a0c0f1804b03220dd426f822501a1012e163808708220864141828706a207ac1c1804b0366036403180fb14ca0e3461884170d0221ec2cb879f0e22169412d8793106a1f2c35a8b6709e626b207dc287136633744eb8973133e2dbc18387c713b21e4443d8e1d04a9018e02580d90366034c043841105060a1c1a881eb00c633740a5827d038203ec10e802304aa0a4c3c787930f2e1f2c2e781ff155503ee141841102960b14163808704320d441c68c31025221ec2118143057d03660d9803b04320a0c6ac8c310dfe068a031c28300c629941c6406388220a0c143806301b22dec0a18b1d060a2b8206cc06303360b1c043841105060ea4143835103d61c4407d812b01b221ac17e817481b3036409580fd0286266c084839e81f7018c14182c508220ea407d814302de04262d28a67060a291a07dc2df10d5018e14182c501aa0b1c043841104320ea41a881eb01f6018c1e3404b85060e0c16280d500760b1c043841104320ea41a881eb03c61a4c09e815b1a36042402580fb078e108c031c06310d62dec16fc5a502df379c1fc8c7280c70a1c0e0816f0ed21d943c987c716ce018c51f8acb0b4a096a031c1c102de1da43c987630fda1db43b282870716044439f80630f3e2c7444f900707fa10e47e38b1080c71c4416f825b00c6299a16fc71107160f4c2f582df1b79108e14381eb19ba08540a581c102de1da43b287930f8e096c0ff8b21159a17ac6de82db1b6107fe1828ffd15d103ee07d81290297052c50c412981fa175a07dc12b050e07ac094817501f603f40ff84e3073d07fe14381ff14c50e7e6568d011a0a0b042a08d3882eb21ac50a89f70b4a32b416d8215192504a6094830506161c4c0ba886b16f60bf62d28fde82eb1c4c1cf87cd0ed62ef40ba84e9044a2b8a084c287021226bc4eb896f177a2742084c417050e108c4d989730e321a945b781c509d21f247ef82250a2a2b2441085eb0a7e1be4257810905fa267a211c7110b4a096c3c988350f96108c4b48abf1359108e2d2871116de25b483384e9044a012c2cb441790d626144bd8bbd1315104610c83de881b15747a84401839a0dd430043dfa19a34ba1d4c2870b7e001c24c429185220d9e143879f08a20de44244291860608be51680b9016e057610a829b03c1048e18181e3042a0a0c117812303ee0a445a8829b02b90a461dd863515460fa40ea837915c908be1f683eb18ae109c1dd82c5058e0ab414841238776435410c86351dae08bc091819909322802117c22f05670eec1f683eb1a6e3402117c27d04320eec31a8ed7010a360c117800b039a2e441598372845f360c1af8365161e2ddc1bc822e82470a1c2c985571fba048a148ce7106220a3c3b74177954e0034554414781b60a42072c44d021d003655380e5001a2f9c39d400d81ca2a9c321800d17a215cc05e8be9185e110c76b807b18d6227410d40e581ca2a9c2b980bd1a5e0fa426381d5145a2fc45f48f830c9a0f3c0f286090892051c28481770562047c1d490d510da18b41b34147954e15cc1f484c7079e2fa40f284490c9a075469785151c8e0a0c0a386f706ce43521eecf1307f2333a1ebc3ed07d6108c67d40e587d2460c5538573017a28b45f880e5042a00ec44340e5954e15cc05e8a2d17e2139c141800d17a207541f4823f1462157c072889907ae14240bb811f0bb21efa1ebce4718390f362f590ba876b09442024059800e086c6a9805911690e861ce83f918f5028e0d880a2873b2cac0e9804321a9038e03c80e2863f187c18f82e484c7433486a41d3873a409c131839d050e358c30f841708563bc486c8eed000e074a131c2631ac6409c1ce4263873a021c1d090130792098a1d0c021073a0864750855d198a04ac7fd862a873b3b641f68cc48737011c61643939c02352c1288e9a86cf0d4411188d711ee2f7c525435d9fde06c410d435383623bea199c0470b7d0c8e14c837705990bbe0f082b300950ba60fc82b31a550b760f082ad0095084639e8047a026011c553413397f6030679483f3111d020e1b381ed22fe00bc6b84047808e) (ReplayFast.packedGroup 6 0xd401b80328147028c14480a70322061c288902701ee031c1368aa700a2126c15e80e704c503de0538187032214448138225114a300455340a381ee029a006c00d01450afe00683148567003418f401380260ba214fc00d06b9015e0068056815b0034056414d80260532149c00d12a5055600681548523004c3a64289801a0e8a143c00d08f10a0e006837e850300343724043801a010a13ec00d053d032600680c881130034044427980260bda13ac00d1635098e0068bea84bf003419b41c3801a070a12dc013081d09560098408849b00342204247801a2d0211fc00d04f108be0068390844f0034471420b801a082a110c00d1151084e00688d283ff004c6cf41fd801a39820f4c00d11d5028600680a083cf003447341e5802634aa0f1c00d12a90786006895083bb004c32441d9801a07f20eac00d121d074e0068ad2839b004c32541c7802622e20cfc013033d07060068b92837f004c1db41b7801a30e20dac013112106ce006911c834f00345d141a5801a42020d1c013037d066e00985c2814b003405240a7801a029a0ccc00d0511060600688f482ff003448e4177801a24520bac00d123105be006890c82d70034499415b801a24d20a7c00d126d052e009853a828f003447e4143801a249209ec00d123d04d600689128253003449d4125801a23e208dc00d12b5044e0068958821f003449e40e5801a250a06fc00d1299034e0068946817b003449140b9801a24b205bc00d12c102a60068908813f003447f409d801a257204ac00d1251021e006895e80fb00344a54075801a24fa037c00d1209016e006890a80a700344974045801a24e2016c00d1221008e0068940803f00344a74019801a2522009c013001b007c0119027001a086422b8287005a0064003805b010e21e40c8824f0089007e00f80531591007e00f806f00a601d425883e903b2273a03ac053003213fc00f90990df2046c1e083e880a7006400f8053008a01d4553898d03d101d6006800702d2021c10c8879049e0882037c0190a020734392825f044a2da459d804b8502183c1a6401f86f2007c006801906f206c4280806f22da171c03e804b00e901f600c83cf089101d600c8379013e0f0c26383e8803f006400681b1057a007a027c61b075d006600c8023801a025410c82bd0151006602781a71c8e1c7c0ea800d204e025435e8aa70cde006401183d5002a04d2011c27d017a008c03a4019809e391c00680950d7a1c7c8138aa70cde0af415581a703aa0d241a5807900e606d400c831b07a901d60279027001a001c10c8495012a0b0c15e869f00fa0034003808710f22c7c01b85890226037c3be84571509013e141800d00a6013c10c80a8809f003410c8053009e07541128007050e011403a805b010e21e4127809505860eac46b808f10d60c442be816b01fa2eba03ac00d2146025202dc00d000e0f5c043842907b9013e027805380b60032027c04f001a0a1c0228581012a003415591630a05013e0278457161e002c022836514bd013e22b800b008a0d7c1b18a7a80970de42e38bf1017a0754392825f044a249c0c08482808b03541fc81d2801b013c866804f00963f140068379145a02e46978aa70ae60be41b3400d9a5e0114027804b1f8a0a1c0068470808b013c553804509260ad421f404583aa089412f8703009e00ec55380d3008a148c2ad8bb307a2227c3ef8fc6808b075411282d1010e013c02590d50e06384c069825f154e1cec39286510076078c143827d0c4601d433582b500a639c458f832b00fa023c22884570fba17ac04e8e4b00f6011452e40879cde0fac5f2407d9a6e0acc73740758cee21ec44f88b9028a129455b87df0b3d013e13e821b02ee409c10d8a2d009e18d41bc81d504fa01d4392870315ca2ff460b8aa680eb086c1bc8a2d227a139c1418075034e02dc03e8e7d06cd01f6143807d011e0394285407d810e0ddc03e8e68816f0de410d913d134101d610d8379227a01d44d0821b010e086c1bc8a2d009e44f427380b7050609f40f28ed7050e35fc2008125021e1134734802c821f39a4087412580420f9c59a4075945a02dc31a8ed706f20a0c10d8125134201d409482f0824b139c51680b704360a1c016813d18660cb42dc82750a4a04947fd800c827b28b405b86351dae0a0c10d82870f3e01d4094c00d0706305c14c8b97183a0d3c7fd85250659049665e811d0247071c04940e38b4e024a06ac0d504c631ea06ac0d5189200bc09290d5202607ac2728129198e0e742a2812305da09fc0428cc081ab049486a80d501c504a606a839d024a43548098cc70bd607ac04780e309c90356143839d024a43548098cc70bd6023c80981eb09ca034c01e80d5042e1ffc11f40d581aa01e401e81eb04fa086c3d490bd0a56220c0a78d58824b43540929013198d04961ce8c970b1217ac0f58c770ca610b48138c488247151419888431891042646481a5024903ee62b82531a0103de0c8905681b3011c2b140a9810e02a410d40d7849e09346b940bb997217ac65b40a9800e02a468e8ed70c6a09f404a82ab03aa0dca054ced70c6a0664141827d012a0aac143808f000e18d476b81d506e60d1c0548379050e0d5404740a9873a17ac1fc8cc681370e2c18c408780ea0de489e40758c6a3b5c0ea8df500ea021c1b982990c01)))) (q (q (ReplayFast.packedGroup 6 0xc41de81591ade06640b186270c5a0dc455384a1023e1afc3488d5721a9058e04981590dc61b6c4ed8163148a11dc15d843b0401058e4ed8447027d056660b83c302d2394c4ed801102c500c65b984c70e3e14540d78fc30c5200c44ed81591fb2111409f41598c52276c109872282a305648a1871f09fa145460191670bb618a40d581510b6505660ac8c030e3e13f428a81ab0b66459c8a18151898e04fc0a885e10331056660185910e3e13f428a81ab0b66459c1828629098a11bc183815905a50cde4378afb15d503ae08e870501d619746ef43319f8a0b460d38fc284c7098c11741f583ea093c6d240f39512126c079860f09b5095610b8199175a35645ff870104f9093635686ab1a09038e515839d0d561ab47a6407f9bce38fc7a682d11e7901860718024806b11ec7a48de31e960ffc79c401b84ba066200ac4fd0d7a1b243168627002a0a443378254802b189c01a807f00c213f403986bd0d921b5c36986290b2a166412682b51a3a01cc0cc80150662102a00ac00f002a006c7318840866341ec5db82f5066d093636485950c4e00d403f806109fa01cc28086bd0dae1b4c3148f170662347484789750816066483d8337048e093219bcb5105be0cd66648cb486630854126c199036608d4205407f89fa01cc36b807f08161e640fe4047808e0932058c047016100960238024865b011c29f4287808e0a1a047c047011d0a0e0238282846f011c11b432b808e11c2064c04701910226023808884eb011c13a425f808e097a18fc0470b3504fe023813e8637011c3a14247808e091a113c047044d082e023820a8443011c1104213808e084a0fec04703f9078e02381e283c3011c0f04319808e1e7a0d9c04703650bde0238abc834b011c0d24199808e06620c0c047030105ae023816a85c7011c588410f808e043a054c04701510ace0238ab0813b011c04e4095808e0252043c047010d01f6023807c853b011c5504285808e27d2140c047144d09fe02389fa84b7011c517422f808e2cda10ec047164108460238ae88393011c58241c5808e2aca0d0c047169d01fe03f8321030b011c03981fd219e084a0a8c469093a137209ec4c71f6904d66918668824333cc1fd892a823313941fd88468157035c68f408d814e028c45284a31461011e255804680ab316c68282511919011e108872905ee00b42e9808d07c20fe402381191c0633cc09083d51eea01540554121941a342a08cc5d1011a0f841fc80470232342c1da8c4c8233174c02383d5023217a2016ca6f005a112c09a40d997de3c7a046c047030a0364053808d05660e12072cc8904a2315a046c0d900160a1402281c5014e09fc09082190606011c10881a106be2c041cc821d0f8a1e5c01080e5011a017c62b40e5827a173c07240d9a0ae048410c8185008e03640a88021039212fc04941c999ea38d402f802d193e093c117415181b2061415983e881b306140a882e50e52084427f80d910ad054609082850432061402280430392054470982bb05c60e742808a7b0d521dba0e4c021039212bc1818617057a19c47a3839d0a022ea453c415180860844553876f0622024c0a88fe8845f028c1ce4185808e34040c281d987ee3d0a0c2c0471a16011c680816907da3c62090c1d9024206148738b12830b08444c1412183b206140239027024107662d8804703b234041178f4307ca3cac108913c845f011c0ec818522fa011c0b48d0a83b310b40c2c18503430844537802c830b09fc255825b030a011c3948211227a233c33488c704a2093c589839d03b21f9c11781a109b105de07e817684c72ca406f41f18d4e07c2130c421080507c6245826281770a046588c17050232c4813831918f2311c01782811962404c6578cb91976151c14e81f101761df4401818504c2024c28c861b166d0c6614090cd19610a761408cb12026409c5ab4281877634ba132c71904c90116022828104222c1a12dc1850539067e272815587f20f22062c0c508b20082062c0c502aa0c94048837704b60314314871b16b6067c23e88cb228211ac0d9425b895e0314048835116be017c22c845d05021c1c56840c584b60e6a048c3250c521c6c062887b01221b7a02ec28500b903860708c94832f17940cb42d189020b4218ac437014d0c1e0238900860b001c27042fd808e119a17cc0471ba90bde02385f485e706b417942f1808e42fa176c0470b750ba6256846c85cf153416b41a9871206a216fc64f023d01061ac804085a3153c2fe410d800e0432149c38b0c5d0a3609590b6845f08bc05342898b1a0ce2131c54b1f1a1cd480242439aea388c1218e78849b0c74123413f85260932048c007012104e6023828c825328f46fc8bd4824b011c09f404f8e1e013a08dc6050d32052a07bc44d025103ae41f811c81cf3b0c765811d1d7a119470340ab914a3c8a038cd8317a635ba01bc037015610b4669405b89aa01c40758533093e2d8469989df12e900de21380aa804702dc092811b0172008c02d8037016e039c31c88270afa309a011c125016e02e401b805b00460d4441380f68237130408d40f788261f243ac811103921c5c2618bf707f204e202dc0b706a21f3c02d802308260492073c285010d016e05c8037016e04941bd805b022204943ae8539023500de05b8309024900d628080a68067) (q (ReplayFast.packedGroup 6 0x35c03082531c4100e6049809d001600e405e805f00ea0d8405b40bd93620d844ec403980720e741fc809c8167433408c409d80160272052cb89066d027604e803901aa024c1d58199034a01640528b6500622eda052c1990062074c707409d8072024c0d280d50756034c10c84e503620664018916d176d00e60498199013a00e4064845708ba037a01cc039014a086406980a310b20fd4045c0d301ca340201cc169098e024c01c80a50936128c25084af033200c415e808b10ca0a94386850906022cfc56e89cd16322e1c089408b801608c40458aec814b016405280bb0192034c00580b3219a2f22059c5a5065a017c05b40a580b200c405282ad1bed0296049832a8073024c0cc80310071015e2b98056813b41ec0d2409781a60e846ad82511db5024e190827b0126027422c822e8127024c2d2871108ba3f0c05e84e90b922b045ba815a8127002c0d0845d016d02468c68414811707441c140598062086a01cce0f034900c60058333042e025c02c821500622bbc69f4031842a0164580803900620664049883a8063085402c8d1d072e09ec01882af012100c6018821500b203bc580865b0c2e34a42f4821707ce092c7a780b310760c4c74386b88063016410a808b014a00c401c80931cd10296018803920263dbc4554031842e00c4045821500b2029480980c70c2a316c1f98242818f0664052800b003205ca052c21703323f14045821500b20424158808b00b20854048c1bb1cd1022e10b80968063085402c803101a6025c0848db3068500c604b821500b200c404889fd021100c60458097042a016401880a50562404c68e40a581160ac404b821500b21a2a018c0970062029204bc26b012e02ae7e281988123022c018821505ae025c02c861507d6090a018c21500b200c416b9013012e0422018c215001601642ac89f10562049401887250cd6347413a824705c1022e10a82cd0116025c0698090814b002c0928090812f09ac0cc836f0749024610a80590685022e10a82cd00b2404c048819906de0e940454091a02600e4135809101273dbc89e409180b20854734408b87ce055c03840618156356a02cc06105a20664138805880c3085c7e2806080ff33cc3f983f31a4a0e747448241139101860cc821511b2016613a8059007222d202cc03d0ffe409c10b821500b20b5c048819904d6089c123820b00723bec16b8091030605ec0c6860b01a627bc20c8be70261016610b821500720b440cc8275048e089c106826b00b2057c0c58191114a0b4c07682e70dee409c06982d30b3e157c1dc84770126018420f809705d201fc1f9808a80b3285c10a821705a60b4400583830542072c813819904d6083410a8217044e09d401c80590b3e157c0a5408b9e12334c78c8dcf01663c7203dc247065500e610a85b900f6029c07b8039042e0b24069808a80f7085c03d86fb225609d203dc039042a085c03d837b044d01ee0528039042a085c07b85b9018e01ec0db902703162294085824701a60434039853101c209144468bc8821b0bcc29b85ab088d042e1bd8038818f085406340a58072085410b80d30b7206440c7808b87ce01ca01cc215042e034c2dc8cf31a3a27bc03d80a50072022c095807281ef085410b80c700f6029401c80a7036e16e416b81a7030e03dc13a8247044e0b9c37b908305a6436c5818f6509e103de19880c781a6031a077c2171865034e0058332818f16e403b404b8e4e305402540c58bd6023a056c1e7093e0c52048c9ed1df502261b7879880e7008422c80718042115c0c0406f836208fc0c582ce80bb31c4668848d1a0500660058333064e00c47da806f0cd618f47e18fc5058a01748668be7034e0064010832700623ed4037866b1f863f14162805d219a075c3958be7154e0c4469782670ede03bc09590f2803301c400c406f864e3f14018872b058e19da025c31d07b100c61938fc317ce086c39d804a8033293c213842d0e4100565db8198801704fc38f800b002a001c4008199027205447b780c720f62edc2f08073103e41f4044820b20ba38ec3618e290d9e386416f4015800e20040cc813905e20bb431681bf0c520e1c14882fd05f23dbc2658395021a0a22005c03102a2006400a86290dae185c28080a709d21c7c3cc8091001621ac0378d83219a36cc05682ab0e7206ac0218516815b0c8c33f406f811e065c04980210a1629e461a832f1481002e31480a703323dbc037800b01260084022835f16aa098a037c62900de360a048c629014e02b460b8d8280df010c0f0825f03c613046be40198a0200c42748151012210741a8837706fa0064037807d88ae023a037c0a700fa03140f181e104be034c0378e9d01ee043a069c45b089e0a0474e82e2818b06647b780c703661784039907d030a08541958c3280fb0c943bb8053027d01be037844d0151014e0cc907b0e7606ca00cc5010386024c02280ad064a1ddc062807d01a6014c00c8ffd0b5a20a2056c093023e0082048c0310d8a024434886ff0a02029c27481510e3e02b44ba898d12f2360c04980210f32047a056c1450c26024434880ad1f8a0b5c86690d506221dbc6978a0b0216196c7f440ad8432029c056808f08ae0a1a056c1550159047e00580fd008a355c5aa822f01be14bc13240318e3e14540d781ad16e63f0c0a88501014e) (ReplayFast.packedGroup 6 0xc411c81ef0efe1ed416c8247072e0c3418784e3008e409c04784c71f86022c0a4807f01620b92045c00902d208a200bc01717f900d641b84ad07f200d2004c009011a09ec052821705560aa418b832503d6001c24a803303e61de43c2800704ba003c005828311d2027405380930116131c1e5849b1b59027676a89e70d520272053c0a704da020426384a3094203c42868102814f003c04781fd14f902960f5808d04360824018827b1a5e023c04bc45d03a90236046832103310186030809681431fdc05c408d801202aa041c7990331002615782b107d20a9406980830012029c1bd81eb044e07ac0468aa28013020c168817d0012069c23b8e87039d00260f581990f56097402c808f01420bfc3bc87890aa202947578f191cea08b4004828d1b9902960f58059011e0fe4050ccd3012b17ac66840939c220d12045ce1121e9020e15283e901a6020c1f58267070a01b2041c1eb00b2020c3bc8f6b01163c6c78c8d7119a23abc6e680c702563c4c40b8f0701ea184c13b84c909aa126c13080d8811739bc697876f0bd60fe432d8c4b006e08ea044c08f08b607a203fc2870246092a03cc45d011d01de44f8725087e0f62025c36f009500f678c803d1ae101d613d805a808301043a5405b83320224039805b0032002c55a8143038a01d45da8a9c80eb002c02d801914760c840188be90279016e02d807500320acc03b868522d60a144908141009d01d603a85a30b4a28da03ac9210e22016c344916b00e901de1a8879880eb11740a3405b853a11740bf4013820a005402d8215022e1e640cc81b50026277c2d58aa680b7005410d813f020e04140ee89df0f32091c0cc85ab20f5005609f805b09fe085c190801480b7002c19080070606384c27484af01f2140c3a0805b131a360c12c8d57008a008418d87fa80b7016c2848503064a0aa41618219000e131c4c6855f027e07fc203827880af003c0cc405585ae445c166403d902239d201dc1cd0af1004e14d8013046a0bba007c031007209ec328800f007600f410c8055196a015c2ae82ad00ee0caa02bc00f07d100f6007803d00ae034c25b8c9e80af00f41fa83f7011500f6007803d07d101562618072807b00c410d803b034e00f4007827b00162d6412a403b801e0fa4007803b2146034c05e8055219a0f2202ac0d3016500ee00780d30076086402a8119079101560078b2b001e034c02a809d007a015401d8219001e034c43e824103820484744405580760864007824f102600f40e080d30242349201dc00f05f6003c01c88a301a611d41298129049e0ae411f80eb007609ec0fc8055078a279a02ac2490ca200c432e86a90cb63a0c67a8a650256140405282ca801f01d400780a30062086c00780550322061c1c0803104f6086415681f900ee00ec5d682c7142e409c01c865100ae01e4343807f04da068c263407f801e00c4707805111a2126c050407981a6233c0998abb07b61a9c19b4057807600c405f8079076608840568d9a80ab029c007c07500ae01fc01c8055001e01d41a8827b04ba034c01880230ede0c4432d8a111a5e0864152887900e639c43f880db0ef2080c3c2809307d639bc1288c4a80ff0aec16287aa80ab003c06980550432364c1f6808a80ab09ec03a80570062003c01c86510f560ab40fc807701a60e140988d2e80470af4722400f80ea01fc152807500fe003c01c857d0ca20af413d821906060d44257831700e6015432b80250016186c108821d170e008a02ac0d300aa017c08781610129031e21a81f0812715f402f83cb0276043a007c07f0432034c1c9827b00fe086403a82bb01263d3c01c8651057a031c12e80d30062131c005800f07060ca45c787a70f461e943d087e10f0e1dfc40a8ba11c8637ac06e856d1c5e126c713400f80ea015c1ba83c3001e2f1411e40c781a63784720407f80ae43343d5407785360b7411a81e480af00c402b8b0d01a6086403b405781a6081469780d318d200c4707827b0072194402b407580ea031c69b8075018e01fc01c80d10afa00c4707827b007219440698bc9119e15cc18c407f81a6086403f40d1818e01d469b80c701a6294a063c07501a6409c8668d1c80eb01d413d80390432031c1ce80d50afa01cc02f810f061622ea063c075001609ec01c8651043200c406380d715ee0cdc1ad80d081af00e43288075001609ec06380d703a207dc1368231210e066c26340d7843200c41118b8917bd031e208807581a6067c1368059018e01d2064c15305bd031e01c8651098e409c06384a3014e07440c48170818f034c09a407580f209b402c82bf0072194411e853300ea002c26982a31606074460f4075862e016201cc03900ea00c45b6409381a61bf203ad0cd012601d410c8199007200c4063803b058e227c13e818703220892063c3e9154e03240498199018e09bc03a8219007200c40d983410466191c0fc8725038d032603a821900720b1c3928b94818f024c10c81990072034c6348be700a1024e00c803880eb01d410c80390032024c06390d501a6032452980d704a6258a06bc0d301f5032686a83f90192094c1f58c4a8193034c1f58cd2818f433403a40bd81a622dc76a8253013b0fbc5b8409380ea06648138aa70126074c028409397ce00e203ac03100e90186069806080eb086c192803880c3))) (q (q (ReplayFast.packedGroup 6 0x1415d81eb0002018416183f9002235c41fb8020802300541fb8f0c800b0014212800100220014192806d06222a9c1f4847f098e126c1f58cec800b00440008005057a33442f58007000207ac06a80cb011d0016004800501460512008c3ed0021005e02f808680230c8400080570022085c0628e4f009200040048e9101b6085c72781eb0066426c3bc87a10a960c840cc825d17c2147414b8329036600b2008c00107f23732002c005000200240088145002e00bc2178f8f045611fc1f483eb19f633b40798aa2805f0fac638401787da001600b80011896319c0048ca5002203540b381eb0066426c3c0875301fe33440308007042e323c2b48c4b02ce1dec398877d10061e043a387790f0a152c01b917302f20f34066800500ce0a4c1034017802e00040f5803321361e04008831100c21d1c1fc839d02ce0da200bc00107f235c2008c2bd0002004400b8cd100ba08ac62b401787da0af400b832100ae085c0f580010066426c3bc87a10a96001c0048d711c9e19d474880490652036c0ed8f0103323f6412e803c802f00041f68dcc800700246748ca9025e3272000c00106a6011a000c003042e001c18181eb006a035427280171922340462b854b0a521dfc3fe8045058600fc68186a90002005467a847319da05247c3861f022a3392000cd030d5214a43be88030efe1f043c08747005e152c0048cab16fe33ec21a816d105e010c000809906da146c83889ea808b00d400b80071a02000c06a8c57001232ac5bf8ca11dba083c4778ce4802f07ac0038003006a13941928321060600248bf877f0ffa1f040228c59195a011c07c82c30096005400b404b9a0a17ec06a8cfd0dc605b4126836d06d6217c11b8329026e0b2a023c0090006305c0a24045800607ac003803509ca0312021c1f5109a33fa01ac00707f200d402181d8806b0fe430f821707f2001c00181eb07920e740218045005207b43be88030efe1ff43bc8785060600d41fc8007000607ac1e4839d0086011401481ed0efa152c03487810e8e00241fb839d1d06377c8b9806b11de3cc2022c3f71b1500d616183f70057395c7a2854b00520b540fa86a90a36147c2c1858520da00ac30e4021800e1b8c01481ed0efa200c18b83250606038c28c90050b061614010402b8e2a1fda010c0cf0bda028405b4003a04e000a00bc3f519ed000e00382bd057607ac7a7882d0efe1ff40018017004200246828d0118e632b45c08cf68043005c00182bd000e0aec0f58f4f105a00846388c5719ea340c06382a719f633b40a48f3319c9008615d82bd000e07ac7a7882d0efe1ff400180170042094406240218012316c61f8c451702314a00bc003057a001c15d81eb1e9e20b43bc87a106a20c8400484af004231c46558d0118ae340c1d8842d002d0086190805700060af400382bb03d63d3c41687790f0a08e410b8009004238b40b4802b192631646398cdf01b60eb4026856d03be076c12e8ca3010a339a015c169085a00aa010c321095e000c15e8007057607ac7a7882d0ef21e841a88009002234146398cad0762005e02287070041004619080570189000e15e8007057607ac7a7882d0f021d4c3bc87850012012c0018055042e0c8400380468007000c30f804b00060af400382bb03d63d3c41687790f0a10b415e80350576005c10b83210021012e001800702d20fe430f83e31e55004e3bc87850025000e15e8007057607ac7a7882d0f021d4c00480430006012c02acf431d36379c41e8f4c8097000c02182bd000e0aec0f58f4f105a1de43c282170642011e1fd80131cb1000e19080570086000a01ac3fb1b1d00460088bc1002634c200bc00907f63522001c2bd000e0aec0f58f4f105a1e043a3823906a20c8418183f9006a011c1fb80cf033a3e441b48f45000601c4033806508aa005a023cd8b1a26366424288a0806b00241fb8e98802f1dfc3fe87790f4217ec16082950222026c0d480fd0bfd004e00d83ca80230fec68740098012409c00b801105520c5c1908013115a00d40c9808104261bec7ff4035855200240ca81690c260d32009c011064206640078317064a023c005845d03d1004600480130ab2004402381eb043600c45f3898103d628c44e740118012004c0f5821b002e00d410682730412156415b80110236191c023c00b13e1004602a80110ffd00d600b8082802707ac10d8031002e004c3c1808304f601ec19a4013802e00d40f582d701d2002401f821b002604043cc8199041607440a64035802e07ac0318008802f002480981eb054a086c01882b1055e0d4414580170cf600d405d811d196a04b44c48fb50062023c0fd824712f625dc13487ae806b19ec0f5821b1f6a01ea00bc1eb054a086c0238035074e09ec00b804b15522682025c1eb0436131c4d08e87011500d602381eb054a086c0cc824704ea083415282af056200d419e833b054207ac113807f13422ecc0644035801607ac0048227204e086c01890db0706074445e81bd00ee142401a831f01cd011e1528047011a0dec1be8088802f0ac41528017009502260f5821b006200640448286811b011c0f582a50436066413a81eb054a086c10681eb054a086c0188b5100ff07ac152821b00620ac4175846b0059011e15781eb054a086c158829904120bd4123838f06f60df400481eb0436) (ReplayFast.packedGroup 5 0x15f402c85dd055a0b1c05d8d01195631c468185a7051e2932003c0870392096c0578041105500160018001007200c403a8fc506f60d4439581d716ea001401180590bba0ab400380090072034c2d2857d1e9a186c06980311d92396c6f380271d35001e003800d00e6017c054400d8122000a004c07300be05ac3428141009e0092003c09f00be259a002c003000200e401880751f8a1cac0eb8b750032001c00285dd055a0b1c05d84c7016a002403988c10049002601c80d30062169432a8cad1a02324c16d82f6800f000c0008039006201d47e2837b0e56075c5ba8019000a177416380bb001201cc184800704fd002606985a50caa138c4b3400580b200060018001042a006400280031f8a0dec00081d70e561774435811d00f205dc0384005800601e400440018006086c03a8fc5000a0abc0178000800b000c00c8079011e05d4038857d000900260ba8071061205bc003d189098d001600780090256001a001c003000a0034008805716a20f7a008c00d042a006c01480110ae637dc14c8052802307dc10a829b002a07e4008802d11020574010803b00390036015800d07f2003a015c00500f6086a002c02b07be0012015c00500ae023c0198096800b2f9c00d800500560002019c215087e0ad45cd402f84ba06ea016c37100b5007600e805a8057014402d400180021012014c69500b5008611a805a802b030c02d40138002095a008c4a900b5003e0008e06801b000463c400980023222003c0011b4d000e000821910f2000c10c800102d21012001c321000208640018c851c69000e1928199001e3322000c003000207ac10d8031050d00163d5805a800707ac000821b006201f2000c0010006001400383eb1a0100161f680018642001c000800319a6085c7288f19005207ac24a801303e5000e00a8021000a0aec00880d5049e14a43bc82c303d6085c14f80090836003400140158022000400380370013008400282bb0022035412785290efe1ff41618001064a01b41f48009002a131c59f849b06ae04cc55d85fb090d008600282bb0022035412785290ef20b0c0008009194a33540978c99057e001415d801101aa093c00082c319aa002465285fb0d52001c0108cd10372049c00a8ccc804300040088005057603541618cd502ca02540fa4011800a0b0c0048021042e00440028001000e00ac219802d002a22da016c3f3086100ae008802921361df4401877f0ffa1e043eb87790f0a001416182bb00020c9418183f300da0e741f8802d005622da016c3f3002a304452880c1077e2aea008c00505860024008802180de3bea008c001000e00441fc83848023)) (q (ReplayFast.packedGroup 1 0x2c5ba8009043e00e47e283510b921c542be80130b4e117400f4009934e017c0a740078006002c00080050072034c03a8fc506f61cac0eb8b75000e) (ReplayFast.packedGroup 0 0x1832100063ed4001800100ea002c00280070012005c03940098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25343 : (runProg 6 (evenMask 217) (s25343,get4 s25343 0) p25343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z937,Z5127,Z937,Z937⟩,⟨Z1894,Z6486,Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R Z7224 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4254 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),(R Z5395 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2146,(R Z6756 u68 68),Z2146,Z2146⟩,⟨Z3124,(R Z7476 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),Z4757,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R Z5692 u106 106),Z1393,Z1393⟩,⟨(R u112 Z2390 112),(R (R Z6881 u68 68) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3254 127),(R Z7745 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,(R (R (R Z4945 u76 76) u86 86) u106 106),Z706,Z706⟩,⟨(R u90 Z1545 90),Z6038,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2700,(R Z7013 u116 116),Z2700,Z2700⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R Z5162 u102 102),Z1031,Z1031⟩,⟨Z1934,(R Z6662 u116 116),Z1934,Z1934⟩,⟨(R Z2990 u26 26),Z7255,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z4322,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1268 90),Z5451,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2223,(R (R Z6790 u68 68) u116 116),Z2223,Z2223⟩,⟨Z3182,(R Z7640 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),(R Z4806 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5751,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2524 49),Z6908,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z7783,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4991 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1631 u24 24),Z6106,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2753,Z7043,Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1081,(R (R Z5343 u86 86) u102 102),Z1081,Z1081⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6714 u68 68),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),(R Z7291 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4494,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1329 90),Z5597,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2258,(R Z6831 u68 68),Z2258,Z2258⟩,⟨Z3211,(R Z7679 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4858,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5836,Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R Z6943 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7843 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5028 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6234,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7115 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3602⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4058 u76 76) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1142,(R Z5365 u86 86),Z1142,Z1142⟩,⟨Z2084,(R Z6735 u68 68),Z2084,Z2084⟩,⟨Z3092,Z7412,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z423 1),(R Z4670 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1349,Z5644,Z1349,Z1349⟩,⟨(R Z2342 u111 111),(R Z6855 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3227,Z7708,Z3227,Z3227⟩⟩,⟨⟨Z676,Z4903,Z676,Z676⟩,⟨Z1515,Z5947,Z1515,Z1515⟩,⟨Z2594,Z6988,Z2594,Z2594⟩,Z3446⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6310,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u127 Z2852 127),Z7165,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),Z5135,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1918 u102 102),Z6538,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),Z7236,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z250,(R Z4270 u86 86),Z250,Z250⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2154,(R (R Z6761 u68 68) u116 116),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z7486 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4765,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5718 u102 102) u106 106),Z1404,Z1404⟩,⟨(R u112 Z2492 112),Z6886,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3261 127),Z7757,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R (R Z4950 u76 76) u86 86),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6054,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z7026,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5175 u106 106),Z1044,Z1044⟩,⟨(R u40 Z1938 40),Z6674,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u90 Z3004 90),Z7263,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4338,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),Z5462,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u111 111),(R Z6810 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3195,Z7644,Z3195,Z3195⟩⟩,⟨⟨Z577,Z4835,Z577,Z577⟩,⟨Z1447,(R Z5794 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6915,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7791 u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5003 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,Z6130,Z1655,Z1655⟩,⟨Z2773,Z7051,Z2773,Z2773⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3911 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,(R Z5349 u86 86),Z1085,Z1085⟩,⟨(R Z2029 u111 111),(R Z6720 u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3061 127),Z7296,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4522,Z349,Z349⟩,⟨(R u90 Z1333 90),Z5603,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,(R Z6839 u68 68),Z2295,Z2295⟩,⟨Z3215,(R Z7685 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z643,(R Z4871 u102 102),Z643,Z643⟩,⟨Z1495,(R Z5850 u106 106),Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6966,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z7849 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5036 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4126 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z5370 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R Z6739 u68 68),Z2122,Z2122⟩,⟨Z3097,Z7432,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,Z5651,Z1363,Z1363⟩,⟨Z2348,(R Z6862 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z7725,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,(R Z4910 u76 76),Z689,Z689⟩,⟨(R Z1522 u26 26),(R Z5986 u68 68),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2598 49),Z6993,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6346,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2870,(R Z7171 u116 116),Z2870,Z2870⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5140,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1925 40),Z6562,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2956 113),(R Z7245 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z263,(R (R Z4286 u86 86) u106 106),Z263,Z263⟩,⟨(R Z1256 u26 26),(R Z5409 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2158,(R (R Z6776 u68 68) u116 116),Z2158,Z2158⟩,⟨(R u127 Z3154 127),(R Z7594 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4790 u86 86) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5729,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6897,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z7762,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,(R Z4964 u76 76),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6066,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),(R Z7031 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z5192,Z1063,Z1063⟩,⟨Z1942,Z6686,Z1942,Z1942⟩,⟨Z3018,Z7281,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z314 15),Z4362,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1321 90),Z5506,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2244 36),(R Z6819 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3199,Z7650,Z3199,Z3199⟩⟩,⟨⟨Z585,(R Z4842 u106 106),Z585,Z585⟩,⟨Z1465,(R (R Z5800 u102 102) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6927,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7809 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z5010 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2778,(R Z7065 u116 116),Z2778,Z2778⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z5354 u86 86) u102 102),Z1095,Z1095⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6725 u68 68),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3071,Z7360,Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),Z4550,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1337 90),(R Z5622 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2319,(R (R Z6845 u68 68) u116 116),Z2319,Z2319⟩,⟨Z3219,Z7689,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),(R Z4876 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5879,Z1500,Z1500⟩,⟨(R u49 Z2551 49),Z6974,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3417⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5048 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1812 u100 100),Z6274,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z7136,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R Z6745 u68 68) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3113,Z7442,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4742 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R Z5656 u106 106),Z1377,Z1377⟩,⟨Z2357,(R Z6873 u68 68),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R Z7730 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R Z4919 u76 76),Z693,Z693⟩,⟨Z1529,(R Z5995 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2633 113),(R Z6998 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R Z887 u20 20),Z5091,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1833 36),Z6434,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u88 Z2889 88),Z7192,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5147,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1929,Z6610,Z1929,Z1929⟩,⟨Z2968,Z7251,Z2968,Z2968⟩⟩,⟨⟨Z272,(R Z4306 u86 86),Z272,Z272⟩,⟨(R u90 Z1262 90),(R Z5434 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2214,(R Z6783 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R Z7624 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4797 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),(R Z5736 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2510 49),Z6902,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z7766 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,(R (R Z4984 u76 76) u106 106),Z721,Z721⟩,⟨(R Z1627 u24 24),Z6086,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),(R Z7035 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R Z5324 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1981 40),(R Z6702 u116 116),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3025 63),Z7286,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4470,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1325 90),(R Z5589 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u36 Z2251 36),(R Z6827 u68 68),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3203,Z7665,Z3203,Z3203⟩⟩,⟨⟨Z590,(R Z4850 u102 102),Z590,Z590⟩,⟨Z1478,(R Z5815 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z6935,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z7837 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5023 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),Z7077,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3591⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4014 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1100 u24 24),(R Z5360 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z6729 u68 68),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z3085,Z7390,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z411 1),(R Z4654 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨Z2328,(R Z6851 u68 68),Z2328,Z2328⟩,⟨Z3223,(R Z7694 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R Z4887 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5915,Z1508,Z1508⟩,⟨(R u113 Z2575 113),Z6981,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3434⟩,⟨⟨Z811,(R Z5056 u76 76),Z811,Z811⟩,⟨Z1817,Z6290,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z7160 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4162 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5388 u86 86) u102 102),Z1181,Z1181⟩,⟨Z2142,(R Z6752 u68 68),Z2142,Z2142⟩,⟨Z3120,Z7452,Z3120,Z3120⟩⟩,⟨⟨Z459,(R Z4750 u76 76),Z459,Z459⟩,⟨Z1388,(R (R Z5673 u102 102) u106 106),Z1388,Z1388⟩,⟨Z2367,(R Z6877 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z7739,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,(R (R Z4940 u76 76) u86 86),Z697,Z697⟩,⟨Z1536,(R (R Z6018 u68 68) u116 116),Z1536,Z1536⟩,⟨(R Z2645 u116 116),(R Z7006 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3488⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z5118 u102 102),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6454,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z939 u20 20),(R Z5129 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1896,Z6494,Z1896,Z1896⟩,⟨(R u113 Z2940 113),Z7227,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4262 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5397 u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2151,(R Z6758 u68 68),Z2151,Z2151⟩,⟨(R u63 Z3127 63),(R Z7480 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4759 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6882 u68 68) u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z7746,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,(R (R Z4946 u76 76) u86 86),Z708,Z708⟩,⟨(R Z1550 u86 86),Z6042,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2701 49),Z7014,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z1032,(R Z5163 u102 102),Z1032,Z1032⟩,⟨(R u40 Z1935 40),(R Z6663 u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2992,Z7256,Z2992,Z2992⟩⟩,⟨⟨(R Z295 u102 102),Z4326,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1287,Z5452,Z1287,Z1287⟩,⟨Z2224,(R Z6791 u68 68),Z2224,Z2224⟩,⟨Z3186,Z7641,Z3186,Z3186⟩⟩,⟨⟨(R Z562 u76 76),Z4811,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1433 90),Z5752,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2525 113),Z6911,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7784 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4993 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1643 88),Z6110,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2767,Z7047,Z2767,Z2767⟩,Z3555⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3885,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1082,(R Z5344 u86 86),Z1082,Z1082⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6716 u68 68),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),Z7292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4502,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),(R Z5599 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u36 Z2262 36),(R Z6834 u68 68),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3212,(R Z7682 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z622 15),(R Z4868 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5840 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6944,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z7846 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),(R Z5033 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6235,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7125 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3613⟩⟩,⟨⟨⟨Z194,(R Z4062 u76 76),Z194,Z194⟩,⟨(R Z1150 u24 24),(R (R Z5366 u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,(R Z6736 u68 68),Z2107,Z2107⟩,⟨Z3094,Z7423,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),Z4706,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨(R Z2344 u111 111),(R Z6857 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3228,(R Z7709 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z677,(R (R Z4905 u76 76) u86 86),Z677,Z677⟩,⟨Z1516,(R Z5958 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R Z6989 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5079 u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6330,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2855,(R Z7167 u116 116),Z2855,Z2855⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z949 84),Z5136,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1919 u102 102),Z6554,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),Z7237,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z256,(R Z4271 u86 86),Z256,Z256⟩,⟨Z1235,(R (R Z5402 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2155,(R Z6762 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z7487 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨Z1413,(R Z5722 u102 102),Z1413,Z1413⟩,⟨(R u112 Z2493 112),Z6891,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7758,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z714,(R (R Z4951 u76 76) u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6058,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7028 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1045,(R Z5177 u106 106),Z1045,Z1045⟩,⟨(R u40 Z1939 40),(R Z6678 u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u90 Z3006 90),Z7268,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4342 u106 106),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),Z5463,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2240 u111 111),(R (R Z6815 u68 68) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3196,Z7646,Z3196,Z3196⟩⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨Z1452,(R Z5795 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6916,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7794 u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5004 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2775,Z7052,Z2775,Z2775⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3974 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R Z5350 u86 86),Z1086,Z1086⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z6721 u68 68),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u127 Z3062 127),Z7332,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4526 u106 106),Z353,Z353⟩,⟨(R u90 Z1334 90),Z5605,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2300,(R Z6842 u68 68),Z2300,Z2300⟩,⟨Z3216,(R Z7686 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),(R Z4873 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R Z5851 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R Z6968 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7850 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5039 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1774 36),Z6254,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2821 63),Z7133,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4127 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z5371 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z6740 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z7434,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4735 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z5652,Z1364,Z1364⟩,⟨Z2354,(R Z6870 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z7726,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,(R (R Z4912 u76 76) u102 102),Z690,Z690⟩,⟨(R Z1525 u26 26),(R Z5990 u68 68),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2609 49),Z6995,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3456⟩,⟨⟨Z864,(R Z5085 u86 86),Z864,Z864⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6410,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u40 Z2871 40),(R Z7185 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5141 u106 106),Z969,Z969⟩,⟨(R u40 Z1926 40),Z6566,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2958 113),Z7246,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z267,(R Z4290 u86 86),Z267,Z267⟩,⟨(R Z1257 u26 26),(R Z5415 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2189,(R Z6777 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z7595,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4791 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5730,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6898 u116 116),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3268 63),(R Z7763 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,(R Z4979 u76 76),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6070,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),Z7032,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5315 u86 86),Z1064,Z1064⟩,⟨Z1943,(R Z6690 u116 116),Z1943,Z1943⟩,⟨(R u63 Z3019 63),Z7282,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4366,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1322 90),Z5507,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2245,(R Z6820 u68 68),Z2245,Z2245⟩,⟨Z3200,Z7651,Z3200,Z3200⟩⟩,⟨⟨Z586,Z4846,Z586,Z586⟩,⟨Z1469,(R (R Z5801 u102 102) u106 106),Z1469,Z1469⟩,⟨(R u113 Z2534 113),Z6930,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7810,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6158 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2779,Z7067,Z2779,Z2779⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R Z5355 u86 86),Z1096,Z1096⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6726 u68 68),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z3073,Z7361,Z3073,Z3073⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4593 u102 102) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1338 90),(R Z5623 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2321,(R Z6846 u68 68),Z2321,Z2321⟩,⟨Z3220,Z7691,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),Z4880,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,Z5883,Z1502,Z1502⟩,⟨(R u113 Z2572 113),Z6977,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3418⟩,⟨⟨(R u79 Z792 79),(R Z5050 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z6278,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7142 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3632⟩⟩,⟨⟨⟨Z218,(R Z4153 u102 102),Z218,Z218⟩,⟨(R u88 Z1162 88),(R (R Z5384 u86 86) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2139,(R Z6746 u68 68),Z2139,Z2139⟩,⟨Z3116,Z7444,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z450 65),(R Z4743 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5660,Z1381,Z1381⟩,⟨Z2358,(R Z6874 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z7731 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,(R Z4920 u76 76),Z694,Z694⟩,⟨Z1530,(R Z6007 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2634 113),Z6999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5093 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u36 Z1834 36),(R Z6438 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u88 Z2900 88),Z7193,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5157 u102 102),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1930,Z6622,Z1930,Z1930⟩,⟨Z2977,Z7252,Z2977,Z2977⟩⟩,⟨⟨Z273,(R Z4308 u86 86),Z273,Z273⟩,⟨(R u90 Z1264 90),(R Z5436 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2217,(R Z6784 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7630 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4798 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1425 84),(R Z5737 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2514 49),Z6905,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7767 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4986 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R Z6090 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2744 113),Z7036,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R Z5326 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R Z6706 u116 116),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z7287 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4478 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1326 90),(R Z5591 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2252,(R Z6828 u68 68),Z2252,Z2252⟩,⟨Z3208,Z7674,Z3208,Z3208⟩⟩,⟨⟨Z591,Z4851,Z591,Z591⟩,⟨Z1479,(R Z5816 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6936,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7839,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5024 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨(R Z2801 u86 86),Z7080,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3594⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4026,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1102 u24 24),(R Z5361 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z2046 40),(R Z6730 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3086,(R Z7395 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R Z4661 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5635 u106 106),Z1343,Z1343⟩,⟨Z2329,(R Z6852 u68 68),Z2329,Z2329⟩,⟨Z3224,Z7695,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R Z4888 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5935,Z1509,Z1509⟩,⟨(R u113 Z2576 113),Z6982,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6299,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u127 Z2847 127),Z7161,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4178,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5389 u86 86) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2143,(R Z6753 u68 68),Z2143,Z2143⟩,⟨(R Z3121 u116 116),(R Z7458 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z460,(R Z4752 u86 86),Z460,Z460⟩,⟨Z1389,(R Z5688 u106 106),Z1389,Z1389⟩,⟨Z2368,(R (R Z6878 u68 68) u116 116),Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z7740,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R (R Z4941 u76 76) u86 86),Z702,Z702⟩,⟨(R u90 Z1538 90),(R (R Z6019 u68 68) u116 116),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u36 Z2661 36),Z7007,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3489⟩,⟨⟨Z917,Z5124,Z917,Z917⟩,⟨(R u36 Z1838 36),Z6474,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2921 49),(R Z7199 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),Z5130,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z6514,Z1897,Z1897⟩,⟨(R u113 Z2943 113),Z7233,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4266 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5398 u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2152,(R Z6759 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3128 63),Z7481,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4760,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,Z5706,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6883 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7755,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R (R Z4947 u76 76) u86 86),Z710,Z710⟩,⟨Z1553,Z6043,Z1553,Z1553⟩,⟨(R u49 Z2705 49),Z7023,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,(R Z5164 u102 102),Z1037,Z1037⟩,⟨(R u40 Z1936 40),Z6666,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u90 Z2995 90),Z7259,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4327,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1315 90),(R Z5455 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2235,(R Z6808 u68 68),Z2235,Z2235⟩,⟨Z3192,Z7642,Z3192,Z3192⟩⟩,⟨⟨Z567,Z4812,Z567,Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5789 u102 102) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2526 113),Z6912,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7785,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5000 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1646 88),Z6118,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2768,Z7048,Z2768,Z2768⟩,Z3559⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1083,(R (R Z5345 u86 86) u106 106),Z1083,Z1083⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6718 u68 68),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z7294,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4506,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1331 90),Z5600,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u112 Z2274 112),(R (R Z6836 u68 68) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3213,Z7683,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4869 u102 102) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,(R Z5841 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z6945,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,(R Z7847 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),(R Z5034 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6242,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2806,Z7127,Z2806,Z2806⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4074 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1151 u24 24),(R Z5367 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,(R Z6737 u68 68),Z2108,Z2108⟩,⟨Z3095,Z7424,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z434 65),Z4726,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5646,Z1356,Z1356⟩,⟨(R Z2345 u111 111),(R (R Z6860 u68 68) u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3229,Z7722,Z3229,Z3229⟩⟩,⟨⟨Z683,(R Z4908 u76 76),Z683,Z683⟩,⟨Z1520,(R Z5962 u68 68),Z1520,Z1520⟩,⟨(R u49 Z2596 49),Z6990,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1827 36),Z6334,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2859,Z7169,Z2859,Z2859⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),Z5137,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1920 u102 102),(R Z6558 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),Z7238,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R (R Z4278 u86 86) u102 102),Z261,Z261⟩,⟨Z1247,(R Z5405 u86 86),Z1247,Z1247⟩,⟨Z2156,(R Z6763 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3152 127),Z7488,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4786 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5723 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u112 Z2499 112),Z6895,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3264,(R Z7760 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z715,(R Z4955 u76 76),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6059,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z7029,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5190,Z1046,Z1046⟩,⟨(R u40 Z1940 40),(R Z6679 u116 116),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u90 Z3009 90),Z7270,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z300,Z4346,Z300,Z300⟩,⟨(R u90 Z1319 90),(R (R Z5474 u102 102) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2241 u111 111),(R Z6816 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,Z7648,Z3197,Z3197⟩⟩,⟨⟨Z580,Z4837,Z580,Z580⟩,⟨Z1454,(R (R Z5796 u102 102) u106 106),Z1454,Z1454⟩,⟨(R u113 Z2531 113),Z6917,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7795 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z5007 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2776,Z7058,Z2776,Z2776⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,(R Z5351 u86 86),Z1093,Z1093⟩,⟨(R u40 Z2033 40),(R Z6722 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3063 127),Z7356,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4534,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1335 90),Z5607,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2316,(R Z6843 u68 68),Z2316,Z2316⟩,⟨Z3217,Z7687,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R Z4874 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5868,Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6969,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7852 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5040 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,Z6262,Z1808,Z1808⟩,⟨(R u63 Z2824 63),(R Z7134 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),(R Z5372 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),(R Z6742 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3107,Z7439,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R Z5654 u102 102),Z1366,Z1366⟩,⟨Z2355,(R (R Z6871 u68 68) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R Z7727 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,(R Z4916 u76 76),Z691,Z691⟩,⟨(R Z1526 u26 26),(R Z5991 u68 68),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2610 49),Z6996,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5086 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6418,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u40 Z2873 40),Z7190,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5145,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1927 40),(R Z6590 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2961,Z7248,Z2961,Z2961⟩⟩,⟨⟨Z270,(R Z4294 u86 86),Z270,Z270⟩,⟨(R Z1259 u26 26),(R Z5416 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2191,(R Z6781 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z7602 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4792 u86 86) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u90 Z1421 90),Z5731,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6899,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3269 63),Z7764,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R (R Z4982 u76 76) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6078,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z7033,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5316 u86 86),Z1065,Z1065⟩,⟨Z1944,Z6694,Z1944,Z1944⟩,⟨(R u63 Z3023 63),(R Z7284 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),Z5508,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2246,(R Z6824 u68 68),Z2246,Z2246⟩,⟨Z3201,(R Z7657 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z588,Z4847,Z588,Z588⟩,⟨Z1470,(R Z5805 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6933,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7815 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5021 u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6162,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,Z7070,Z2781,Z2781⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1097 u24 24),(R (R Z5356 u86 86) u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z2040 40),(R Z6727 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3080,Z7387,Z3080,Z3080⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4594 u102 102) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1339 90),(R Z5624 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2326,(R Z6847 u68 68),Z2326,Z2326⟩,⟨Z3221,Z7692,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),Z4881,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5891,Z1503,Z1503⟩,⟨(R u113 Z2573 113),(R Z6979 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3420⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5054 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1814 u100 100),(R Z6282 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R Z7149 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4154 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5385 u86 86) u102 102),Z1167,Z1167⟩,⟨Z2140,(R Z6747 u68 68),Z2140,Z2140⟩,⟨(R Z3118 u116 116),(R Z7450 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4748 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5661,Z1382,Z1382⟩,⟨Z2365,(R (R Z6875 u68 68) u116 116),Z2365,Z2365⟩,⟨(R u63 Z3247 63),Z7737,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,(R (R Z4937 u76 76) u86 86),Z695,Z695⟩,⟨(R u90 Z1532 90),(R Z6010 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩,⟨⟨(R Z889 u26 26),Z5099,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6442,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7196,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5158 u102 102) u106 106),Z1023,Z1023⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨(R Z2987 u26 26),Z7253,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z275,(R Z4310 u86 86),Z275,Z275⟩,⟨(R u90 Z1265 90),Z5442,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2218,(R Z6785 u68 68),Z2218,Z2218⟩,⟨Z3175,(R Z7631 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4801,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5744,Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6906,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7768,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4988 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,Z6094,Z1629,Z1629⟩,⟨(R u113 Z2745 113),Z7038,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z5340 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,Z6710,Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z7288,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4486 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1327 90),Z5595,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u36 Z2256 36),(R Z6829 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3209,(R Z7675 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨Z1480,(R Z5820 u106 106),Z1480,Z1480⟩,⟨Z2541,Z6937,Z2541,Z2541⟩,⟨Z3352,(R Z7840 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5026 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1723 36),Z6214,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7104 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4038,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1129,(R Z5362 u86 86),Z1129,Z1129⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6731 u68 68),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3087,(R Z7396 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),(R Z4662 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R Z5636 u106 106),Z1344,Z1344⟩,⟨Z2338,(R (R Z6853 u68 68) u116 116),Z2338,Z2338⟩,⟨Z3225,Z7696,Z3225,Z3225⟩⟩,⟨⟨Z669,Z4901,Z669,Z669⟩,⟨Z1510,Z5939,Z1510,Z1510⟩,⟨(R u113 Z2577 113),Z6984,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),Z6303,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2849 127),Z7162,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5390 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2144,(R Z6754 u68 68),Z2144,Z2144⟩,⟨(R Z3122 u116 116),Z7459,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z472,Z4753,Z472,Z472⟩,⟨Z1390,(R Z5690 u106 106),Z1390,Z1390⟩,⟨(R u112 Z2377 112),(R Z6879 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3252 127),Z7742,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,(R (R (R Z4943 u76 76) u86 86) u102 102),Z704,Z704⟩,⟨(R u90 Z1539 90),(R Z6022 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u36 Z2664 36),Z7011,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3491⟩,⟨⟨Z934,Z5125,Z934,Z934⟩,⟨Z1871,Z6478,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z7200,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z941 u20 20),(R Z5131 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,(R Z6522 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2946 113),(R Z7235 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R Z4267 u86 86),Z247,Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5400 u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2153,(R Z6760 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3138 63),Z7484,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4761 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1401,(R Z5717 u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6884,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7756 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R (R Z4949 u76 76) u86 86),Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6050,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7024 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5169,Z1038,Z1038⟩,⟨(R u40 Z1937 40),Z6670,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u90 Z2998 90),(R Z7262 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4334 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1316 90),(R Z5457 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2236 u111 111),(R Z6809 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3194,Z7643,Z3194,Z3194⟩⟩,⟨⟨Z576,Z4827,Z576,Z576⟩,⟨(R u84 Z1438 84),(R Z5793 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),(R Z6914 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z7788 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5001 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u88 Z1647 88),Z6122,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2769,(R Z7050 u116 116),Z2769,Z2769⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3895,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1084,(R Z5347 u86 86),Z1084,Z1084⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6719 u68 68),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),Z7295,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4510,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1332 90),(R Z5601 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6837 u68 68),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3214,Z7684,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4870 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R Z5844 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6960,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z7848,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R Z5035 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6246,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2814 63),Z7128,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4118 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R Z5368 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,(R Z6738 u68 68),Z2109,Z2109⟩,⟨Z3096,Z7429,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),Z4730,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,Z5650,Z1361,Z1361⟩,⟨(R Z2347 u111 111),(R Z6861 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7724 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4909 u76 76),Z688,Z688⟩,⟨(R Z1521 u26 26),(R Z5966 u68 68),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2597 49),Z6992,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5081 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),(R Z6338 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u40 Z2862 40),(R Z7170 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z951 84),(R Z5139 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1922 u102 102),(R Z6559 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),Z7243,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R (R Z4279 u86 86) u102 102),Z262,Z262⟩,⟨Z1248,(R Z5407 u86 86),Z1248,Z1248⟩,⟨Z2157,(R Z6769 u68 68),Z2157,Z2157⟩,⟨(R u127 Z3153 127),Z7567,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4788 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5724 u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6896,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3265 63),Z7761,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,(R (R Z4957 u76 76) u102 102),Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6062,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),Z7030,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,Z5191,Z1048,Z1048⟩,⟨Z1941,Z6682,Z1941,Z1941⟩,⟨(R Z3012 u106 106),(R Z7280 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1320 90),(R Z5491 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2242,(R Z6818 u68 68),Z2242,Z2242⟩,⟨Z3198,(R Z7649 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z581,(R Z4840 u102 102),Z581,Z581⟩,⟨Z1464,(R (R Z5799 u102 102) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6921,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z7805 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R Z5009 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2777,Z7062,Z2777,Z2777⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3986 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,(R Z5352 u86 86),Z1094,Z1094⟩,⟨(R u40 Z2034 40),(R Z6723 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3068,(R Z7359 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u40 Z366 40),Z4542,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1336 90),(R (R Z5618 u102 102) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2318,(R Z6844 u68 68),Z2318,Z2318⟩,⟨Z3218,Z7688,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R Z4875 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5872,Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6971,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3412⟩,⟨⟨(R u79 Z787 79),(R Z5045 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,Z6270,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z7135,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1159 88),(R (R Z5382 u86 86) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R Z6744 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,(R Z7441 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),(R Z4740 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5655,Z1369,Z1369⟩,⟨Z2356,(R Z6872 u68 68),Z2356,Z2356⟩,⟨(R u63 Z3238 63),Z7728,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4918 u76 76),Z692,Z692⟩,⟨(R u90 Z1527 90),(R Z5994 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2632 113),Z6997,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5087 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u36 Z1832 36),Z6430,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2881 u24 24),Z7191,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5146,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1928 40),(R Z6591 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2965,Z7249,Z2965,Z2965⟩⟩,⟨⟨Z271,(R Z4302 u86 86),Z271,Z271⟩,⟨(R Z1260 u26 26),(R Z5417 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2212,(R Z6782 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z7621,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4796 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5735 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6900,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3271 63),Z7765,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z720,(R Z4983 u76 76),Z720,Z720⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R u113 Z2739 113),(R Z7034 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R (R Z5318 u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6698,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z7285,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4466,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),Z5587,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u36 Z2250 36),(R (R Z6826 u68 68) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3202,Z7663,Z3202,Z3202⟩⟩,⟨⟨Z589,Z4848,Z589,Z589⟩,⟨Z1471,(R Z5814 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6934,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7816 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,Z7072,Z2790,Z2790⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1098 u24 24),(R Z5358 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R (R Z6728 u68 68) u116 116),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z3082,(R Z7389 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4610 u102 102),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1340 90),Z5630,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2327,(R Z6850 u68 68),Z2327,Z2327⟩,⟨Z3222,Z7693,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R Z4886 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z5895,Z1504,Z1504⟩,⟨(R u113 Z2574 113),Z6980,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3432⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5055 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1815 u100 100),Z6286,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z7159,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4155 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R (R Z5387 u86 86) u102 102),Z1168,Z1168⟩,⟨Z2141,(R Z6749 u68 68),Z2141,Z2141⟩,⟨(R Z3119 u116 116),Z7451,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z455,(R Z4749 u76 76),Z455,Z455⟩,⟨Z1387,Z5662,Z1387,Z1387⟩,⟨Z2366,(R Z6876 u68 68),Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R Z7738 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,(R (R Z4939 u76 76) u86 86),Z696,Z696⟩,⟨(R u90 Z1533 90),(R Z6011 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2636 113),Z7003,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5116,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6446,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2912,Z7197,Z2912,Z2912⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z5159 u102 102),Z1025,Z1025⟩,⟨Z1932,Z6658,Z1932,Z1932⟩,⟨(R Z2989 u26 26),(R Z7254 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z284,Z4318,Z284,Z284⟩,⟨(R u90 Z1267 90),(R Z5447 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2219,(R Z6788 u68 68),Z2219,Z2219⟩,⟨Z3177,Z7638,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4804 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1429 84),Z5750,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2518 49),Z6907,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7773 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4990 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),Z6098,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,Z7041,Z2750,Z2750⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5341 u86 86),Z1075,Z1075⟩,⟨Z2019,(R Z6713 u68 68),Z2019,Z2019⟩,⟨(R u127 Z3049 127),(R Z7290 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4490,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1328 90),Z5596,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u36 Z2257 36),(R Z6830 u68 68),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3210,Z7677,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z620 15),Z4857,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1481,Z5835,Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z6941,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3366,(R Z7841 u116 116),Z3366,Z3366⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5027 u76 76) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1737,(R Z6222 u116 116),Z1737,Z1737⟩,⟨(R (R Z2803 u86 86) u102 102),Z7105,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3601⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4046,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1141,(R (R Z5364 u86 86) u102 102),Z1141,Z1141⟩,⟨Z2083,(R Z6733 u68 68),Z2083,Z2083⟩,⟨Z3091,Z7411,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z420 1),(R Z4663 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1345,(R Z5637 u106 106),Z1345,Z1345⟩,⟨Z2341,(R Z6854 u68 68),Z2341,Z2341⟩,⟨Z3226,(R Z7702 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z671,Z4902,Z671,Z671⟩,⟨Z1514,(R Z5943 u116 116),Z1514,Z1514⟩,⟨(R Z2593 u116 116),Z6987,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3441⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),Z6307,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2850 127),(R Z7164 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5392 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2145,(R Z6755 u68 68),Z2145,Z2145⟩,⟨(R Z3123 u116 116),Z7466,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z480 u26 26),Z4756,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5691 u106 106),Z1392,Z1392⟩,⟨(R u112 Z2378 112),(R Z6880 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3253 127),Z7744,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,(R (R Z4944 u76 76) u86 86),Z705,Z705⟩,⟨Z1542,Z6030,Z1542,Z1542⟩,⟨(R Z2669 u20 20),Z7012,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3493⟩,⟨⟨Z935,Z5126,Z935,Z935⟩,⟨Z1881,(R Z6482 u116 116),Z1881,Z1881⟩,⟨(R u49 Z2930 49),Z7201,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25343 ok25343)
