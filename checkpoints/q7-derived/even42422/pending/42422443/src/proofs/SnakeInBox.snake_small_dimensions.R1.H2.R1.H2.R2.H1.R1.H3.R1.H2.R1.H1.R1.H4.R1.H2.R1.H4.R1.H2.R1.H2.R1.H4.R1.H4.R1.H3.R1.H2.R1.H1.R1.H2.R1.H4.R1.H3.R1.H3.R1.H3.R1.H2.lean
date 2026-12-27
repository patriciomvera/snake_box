import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s29224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 1117009263874179100) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 1004413777510744084) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 1098955282677366796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 92918464454789) (lf 1116971880478375952) (lf 92918464454789) (lf 92918464454789)) (node (lf 136351858475176) (lf 1080959575597203502) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 120952655151152) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 8117396136133673811988) (lf 17249018081) (lf 17249018081))) (node (node (lf 720655664502898824) (lf 622620) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99739700883462732043010058) (lf 1008919572671742028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150666052579048063144) (lf 1098987168514957382) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 945853783786012720) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 123159127523406) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 891787499385962504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 765686706665242632) (lf 7852679251) (lf 7852679251)) (node (lf 3342691) (lf 9003056040948131495986) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1204363) (lf 136350717468792) (lf 1204363) (lf 1204363)) (node (lf 62126769446959) (lf 954858789789138990) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555767885) (lf 1004403883113906214) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389615707) (lf 9002893890470824935436) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476885643) (lf 783705505100316688) (lf 11476885643) (lf 11476885643)) (node (lf 96718788228421268019740704) (lf 8855401021365870575662) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 827461) (lf 1004423675128807474) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 8117477200926966628372) (lf 3178765) (lf 3178765))) (node (node (lf 14161436819) (lf 14362673238) (lf 14161436819) (lf 14161436819)) (node (lf 51132458688525) (lf 123153624596556) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 990907379560972370) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 1044942872669356080) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 1099000913752653832) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 6789203534629336137736) (lf 16309182643) (lf 16309182643)) (node (lf 3178869) (lf 9003002001051137835064) (lf 3178869) (lf 3178869)))) (node (node (node (lf 565253) (lf 123156241842252) (lf 565253) (lf 565253)) (node (lf 16443187379) (lf 116559507521600) (lf 16443187379) (lf 16443187379)) (node (lf 14832845012) (lf 1099000915765919782) (lf 14832845012) (lf 14832845012)) (node (lf 1056863) (lf 8707908114877520871436) (lf 1056863) (lf 1056863))) (node (node (lf 79174300680324) (lf 1080943082922835984) (lf 79174300680324) (lf 79174300680324)) (node (lf 15369674949) (lf 136347495432250) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 891803990382477350) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 12214288438) (lf 12282159251) (lf 12282159251)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 131957302051044) (lf 1062970465587028060) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359055) (lf 1062964968028782640) (lf 3359055) (lf 3359055))) (node (node (lf 100617059360903) (lf 11275304988) (lf 100617059360903) (lf 100617059360903)) (node (lf 990909030104334484) (lf 1004411577950584844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205973) (lf 9002839845076273135624) (lf 136905641205973) (lf 136905641205973)) (node (lf 3383707) (lf 9002956971651933814852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 9664299024) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669479) (lf 1080980470076670036) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 1044940128319766570) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 945837291111579668) (lf 2023615) (lf 2023615))) (node (node (lf 1187857) (lf 9150539902853831098384) (lf 1187857) (lf 1187857)) (node (lf 1630405) (lf 981901273039798336) (lf 1630405) (lf 1630405)) (node (lf 1621361844068098150) (lf 1098986069003329604) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326251) (lf 9002812842170206535722) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875818004) (lf 14227767360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102158438020456222141603906) (lf 107764958093380) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385)) (node (lf 3293529) (lf 7453376416366379712562) (lf 3293529) (lf 3293529))) (node (node (lf 127555698237576) (lf 8322023452) (lf 127555698237576) (lf 127555698237576)) (node (lf 8120885333) (lf 81370236190740) (lf 8120885333) (lf 8120885333)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247)) (node (lf 1597468) (lf 9003074066341757288518) (lf 1597468) (lf 1597468))))) (node (node (node (node (lf 155655) (lf 11275624476) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 1008926169741606940) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191345281055680184474) (lf 990896931314827284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 7231952416195958210572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 756683911430455428) (lf 92368640933904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1564735) (lf 954858784151830574) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 129755190755376) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 14630469660) (lf 3422724115) (lf 3422724115)) (node (lf 129207314800843) (lf 1008922871206674508) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960523) (lf 1004418179181199434) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 1098976173398310960) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 123159530176596) (lf 1564815) (lf 1564815)) (node (lf 5704933445) (lf 945860934235734024) (lf 5704933445) (lf 5704933445)) (node (lf 8255332435) (lf 8707628889501600137224) (lf 8255332435) (lf 8255332435)) (node (lf 3309929) (lf 7748515317645549535288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 1369155862660497424) (lf 95668786921518) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 53332555702301) (lf 909832139229970470) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 1155085) (lf 9150368766067990708240) (lf 1155085) (lf 1155085)) (node (lf 614467) (lf 1080959576402952238) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1098983324385181746) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 8117513229723985657876) (lf 3457297) (lf 3457297))) (node (node (lf 1243008891726479364) (lf 16644374648) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 59928551661581) (lf 8043735292514105196622) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1044950569250971730) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260743) (lf 945864778902454320) (lf 3260743) (lf 3260743))) (node (node (lf 19596607492) (lf 16107143280) (lf 19596607492) (lf 19596607492)) (node (lf 64327135043605) (lf 860278797688422412) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 7748434226463977652232) (lf 66528306159701) (lf 66528306159701)) (node (lf 3252619) (lf 8117459212916736180292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 1008919577168183374) (lf 10000375941) (lf 10000375941)) (node (lf 1515669) (lf 136350717116480) (lf 1515669) (lf 1515669)) (node (lf 778331) (lf 1004400584847409194) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8560036929110215540756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301723147) (lf 1080943082922934288) (lf 5301723147) (lf 5301723147)) (node (lf 1630279) (lf 954876376337989690) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 945863686705791044) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 1974479) (lf 8855446078252865290324) (lf 1974479) (lf 1974479)) (node (lf 7449927727) (lf 1099000919389798492) (lf 7449927727) (lf 7449927727)) (node (lf 3539279) (lf 1098999263142838320) (lf 3539279) (lf 3539279))) (node (node (lf 8486285992611741450374) (lf 927837185984806940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 1004423672578670604) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498644) (lf 8560172030501967134728) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 10939293760) (lf 8707908145663846449220) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 11208417415) (lf 119856431841296) (lf 11208417415) (lf 11208417415)) (node (lf 7010591510958326464662) (lf 119858042732634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 105015306240048) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1098959680723877908) (lf 2105473) (lf 2105473))) (node (node (lf 18143082815497) (lf 8265123208911926280208) (lf 18143082815497) (lf 18143082815497)) (node (lf 1630345) (lf 1080981565829988416) (lf 1630345) (lf 1630345)) (node (lf 132506789404841) (lf 1004413780866187334) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522863) (lf 8560118005998136262698) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 16107044928) (lf 270363) (lf 270363)) (node (lf 102158438020456222074355730) (lf 630578720997998600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 9002641686692668473352) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490139) (lf 8707755013380910923826) (lf 3490139) (lf 3490139))) (node (node (lf 1342130966965346314) (lf 131948912148508) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 189122443133012) (lf 801722103908155412) (lf 189122443133012) (lf 189122443133012)) (node (lf 9150697582724241866934) (lf 7453151215494289850380) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 13087719478) (lf 8707854105766852788298) (lf 13087719478) (lf 13087719478))))) (node (node (node (node (lf 1138821) (lf 113260637044764) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 123153624596508) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810525) (lf 1044916484390510612) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 8707691942095406694412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2885902347) (lf 981877087407915024) (lf 2885902347) (lf 2885902347)) (node (lf 516143) (lf 1116988373153087534) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 1015836) (lf 10134659219) (lf 10134659219)) (node (lf 981897982089117834) (lf 981902372551442508) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 1044946177043005514) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 990893079265738800) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 119861129461846) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158341) (lf 1004423672310235144) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 882780298319101960) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 9002893914660080746552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 131952334995514) (lf 1409359877) (lf 1409359877)) (node (lf 1378164161762451474) (lf 11274911802) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 68725718556701) (lf 945847187588923430) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 8560199054298754662412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944059559941) (lf 8855256889685120040976) (lf 15944059559941) (lf 15944059559941)) (node (lf 1663171) (lf 954863182198341686) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1004411580903374904) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 8560280123490093989908) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046450943836164) (lf 11677466670) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12249124504285601103884) (lf 8265105228598277226574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792429645) (lf 1098993770618060882) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195211) (lf 1098987168514752560) (lf 3195211) (lf 3195211))) (node (node (lf 1324114369164197927) (lf 11274764316) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 134704470319301) (lf 76972189679628) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 9002812823478508863496) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3219847) (lf 7748542345840383574084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 123156242071648) (lf 1105927) (lf 1105927)) (node (lf 134152768077972) (lf 123156577386572) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827035) (lf 1004410480452206634) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7231889370199221420052) (lf 2105567) (lf 2105567))) (node (node (lf 9731956871) (lf 7896134284241535614992) (lf 9731956871) (lf 9731956871)) (node (lf 12027736546106338197510) (lf 1117024657037197370) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1004423676336767044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8707745999584586399782) (lf 3260709) (lf 3260709))) (node (node (lf 6107144219) (lf 622650) (lf 6107144219) (lf 6107144219)) (node (lf 1843345) (lf 1080980467123880020) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 1099005860212703327) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 7231952437086679138354) (lf 3277139) (lf 3277139))) (node (node (lf 128105521160359) (lf 954863182198259740) (lf 128105521160359) (lf 128105521160359)) (node (lf 118211661586583) (lf 1062926485121916940) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 8560199052099731406856) (lf 8121147447) (lf 8121147447)) (node (lf 819744752043212816) (lf 8560199086184591867974) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1188959098322862084) (lf 9664692240) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9076653868811560468630) (lf 1117024660258488432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 107764957872176) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 7453286327881157722132) (lf 8658067521) (lf 8658067521))) (node (node (lf 10035172900632860393480) (lf 9150666003643397701648) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15637979273) (lf 1117015860944044096) (lf 15637979273) (lf 15637979273)) (node (lf 16175145189) (lf 990900782491205702) (lf 16175145189) (lf 16175145189)) (node (lf 3195187) (lf 8560172049193664806954) (lf 3195187) (lf 3195187))) (node (node (lf 188431) (lf 14227767372) (lf 188431) (lf 188431)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194349) (lf 6789068426640514777096) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 8707773027779420438578) (lf 3318163) (lf 3318163))) (node (node (lf 129204361715851) (lf 963883575726948380) (lf 129204361715851) (lf 129204361715851)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 8121147449) (lf 828739301008605196) (lf 8121147449) (lf 8121147449)) (node (lf 1335372) (lf 8707908153360427843666) (lf 1335372) (lf 1335372))))) (node (node (node (node (lf 1138823) (lf 11275624512) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260774) (lf 95668786380846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398294605) (lf 1098983322371915796) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410180968632) (lf 7748515293456293724172) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11476770955) (lf 92368641425424) (lf 11476770955) (lf 11476770955)) (node (lf 11806208975238511067168) (lf 1080959575597350958) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693637) (lf 909832140035276850) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8117459186528457113620) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 1376320) (lf 12013723795) (lf 12013723795)) (node (lf 51132458688581) (lf 1080983764853276748) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 891820483057057840) (lf 3195205) (lf 3195205))) (node (node (lf 15100813457) (lf 14362312790) (lf 15100813457) (lf 15100813457)) (node (lf 7852499029) (lf 1062954524547579912) (lf 7852499029) (lf 7852499029)) (node (lf 16577880275) (lf 990866690986606600) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 8707809059874974351416) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 123156241842240) (lf 106501) (lf 106501)) (node (lf 16308920467) (lf 131952670539834) (lf 16308920467) (lf 16308920467)) (node (lf 123709890978005) (lf 1004423674323501094) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227553884) (lf 9002956940865608237068) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9887797112474035109892) (lf 79169937997840) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11953868503918561476612) (lf 954863184882860086) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 1098983324787834936) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 9003056024455457079316) (lf 3375389) (lf 3375389))) (node (node (lf 116558232961156) (lf 123156980039726) (lf 116558232961156) (lf 116558232961156)) (node (lf 12322920488879339913230) (lf 1008919574550937678) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788191944845590604) (lf 1044956066809110620) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375437) (lf 1062960569982206000) (lf 3375437) (lf 3375437))) (node (node (lf 96218610196615) (lf 116559507521564) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330671253) (lf 882810539720867852) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250566740) (lf 7748461248061741924360) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3473789) (lf 9002920942854914785348) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508531) (lf 981897979739455566) (lf 65424767508531) (lf 65424767508531)) (node (lf 12987084341976450695200) (lf 945860936517435434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 828743699055116308) (lf 2056415) (lf 2056415))) (node (node (lf 11745222791) (lf 7896161305839299887120) (lf 11745222791) (lf 11745222791)) (node (lf 13893165191) (lf 131948912148544) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 1062957277017636932) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 891806189405732906) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 16643981370) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 630578717843881992) (lf 16040911055) (lf 16040911055)) (node (lf 3178841) (lf 7748515314347014651954) (lf 3178841) (lf 3178841))) (node (node (lf 127555698237606) (lf 116553870213148) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568553951382) (lf 1004393986301149204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 8707854069482969071624) (lf 16712130791) (lf 16712130791)) (node (lf 927831143100301328) (lf 8707854103567829532742) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 145136608681990) (lf 79169937702928) (lf 145136608681990) (lf 145136608681990)) (node (lf 12416639145) (lf 7822239238048180518958) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 111063492804656) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7231952420594004721684) (lf 8657969249) (lf 8657969249))) (node (node (lf 9731956873) (lf 11677319196) (lf 9731956873) (lf 9731956873)) (node (lf 50033081294923) (lf 136347764326464) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081641) (lf 1044943972181205062) (lf 16712081641) (lf 16712081641)) (node (lf 3506487) (lf 8707908131370195288106) (lf 3506487) (lf 3506487))) (node (node (lf 1319063) (lf 16107044940) (lf 1319063) (lf 1319063)) (node (lf 133605092909203) (lf 860288693024784392) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248952557) (lf 8559955857719852957704) (lf 17248952557) (lf 17248952557)) (node (lf 3490145) (lf 9002956961756329164850) (lf 3490145) (lf 3490145))) (node (node (lf 15906201741) (lf 113258019799068) (lf 15906201741) (lf 15906201741)) (node (lf 104576584825608357357895706) (lf 891794096455729172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034793) (lf 945832893065068556) (lf 8658034793) (lf 8658034793)) (node (lf 14228676692) (lf 9003056064037875679324) (lf 14228676692) (lf 14228676692)))))) (node (node (node (node (node (lf 90117) (lf 16107724912) (lf 90117) (lf 90117)) (node (lf 26941189349391) (lf 116556554731548) (lf 26941189349391) (lf 26941189349391)) (node (lf 138003407855819) (lf 945860935041040404) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 7231925394598193938444) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731907717) (lf 79173158928400) (lf 9731907717) (lf 9731907717)) (node (lf 32439015923739) (lf 1116988373153038382) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 122610311200816) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 8560117993903508357140) (lf 17248952545) (lf 17248952545))) (node (node (lf 1204243) (lf 13825064988) (lf 1204243) (lf 1204243)) (node (lf 99740291179273090748661770) (lf 1117005965339246668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1099000917913403462) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 990889780730806320) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 136353267253326) (lf 1564827) (lf 1564827)) (node (lf 8929206034056095482002) (lf 909832137216704520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219)) (node (lf 3178857) (lf 9003074055346641010738) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335435) (lf 11275624572) (lf 1335435) (lf 1335435)) (node (lf 62125695688721) (lf 1008901985317683246) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057749) (lf 882810541465698342) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 7453376395475658784780) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624369291) (lf 7822203192758487072784) (lf 13624369291) (lf 13624369291)) (node (lf 1597507) (lf 8855446057362144362542) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1044940128856637490) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 8560199058696801173524) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 14631108698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59928551710733) (lf 1117024657037197388) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 990907373118521426) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 1062957271447273520) (lf 3162439) (lf 3162439))) (node (node (lf 2392068) (lf 136354475212896) (lf 2392068) (lf 2392068)) (node (lf 64327672045637) (lf 860268902083624972) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 7231925392399170682888) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277173) (lf 8707908139066776682552) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9463472261) (lf 131952334995532) (lf 9463472261) (lf 9463472261)) (node (lf 1466517) (lf 119858042454080) (lf 1466517) (lf 1466517)) (node (lf 15034196180) (lf 105014769352746) (lf 15034196180) (lf 15034196180)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 1116971880478670864) (lf 1171471) (lf 1171471)) (node (lf 14295801989) (lf 8322023482) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 945847186716229670) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 12214435894) (lf 14429642899) (lf 14429642899)) (node (lf 16040714383) (lf 8855419056655101018196) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 1062972122370768988) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 1098993765584617520) (lf 3408207) (lf 3408207))) (node (node (lf 127005875364007) (lf 95661404307484) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098999269653364884) (lf 909832137485139980) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 7453367386077380771848) (lf 16712114405) (lf 16712114405)) (node (lf 3408255) (lf 8560280149878373056580) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 116559507849300) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1062954526829281322) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 990873288056373268) (lf 1958111) (lf 1958111))) (node (node (lf 9346855575561) (lf 954842294161932304) (lf 9346855575561) (lf 9346855575561)) (node (lf 15637995717) (lf 1080980466318344256) (lf 15637995717) (lf 15637995717)) (node (lf 1621361844068098148) (lf 1099000917779185732) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359023) (lf 7231952432688632627242) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875817996) (lf 14362001472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102157552558725185994768402) (lf 127556167467103) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 8117197971152999383048) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342681) (lf 7748524321546269409330) (lf 3342681) (lf 3342681))) (node (node (lf 1400875) (lf 116553870311452) (lf 1400875) (lf 1400875)) (node (lf 8120967255) (lf 122605479002132) (lf 8120967255) (lf 8120967255)) (node (lf 16577781975) (lf 666609713886167052) (lf 16577781975) (lf 16577781975)) (node (lf 11678277678) (lf 8707809069770579001418) (lf 11678277678) (lf 11678277678))))) (node (node (node (node (lf 155659) (lf 10939219996) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 119855089664028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9224371956933029675162) (lf 990873288258060308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 7453313345080875483148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1138699) (lf 92368641032208) (lf 1138699) (lf 1138699)) (node (lf 532543) (lf 963865983540789294) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 134153237332016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 15033171996) (lf 5570207763) (lf 5570207763)) (node (lf 120410416439435) (lf 1080980466318344268) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 990902981514461258) (lf 7449960491) (lf 7449960491)) (node (lf 3408193) (lf 882806686598234160) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 131955623329876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852433491) (lf 945830694914506760) (lf 7852433491) (lf 7852433491)) (node (lf 8255332403) (lf 9002776794681489833992) (lf 8255332403) (lf 8255332403)) (node (lf 3342697) (lf 8117450199120411656248) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 10939269178) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 100066832941110) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 909818390569893926) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 9002902897670079692812) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 783705508321542160) (lf 15944059559947) (lf 15944059559947)) (node (lf 680003) (lf 1116988373421981742) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 8560235087493820203028) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046450943836164) (lf 1376380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 59929625468941) (lf 8265096221399022469198) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792478797) (lf 1062964973599031378) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293511) (lf 990900775847247920) (lf 3293511) (lf 3293511))) (node (node (lf 19596607492) (lf 16644014200) (lf 19596607492) (lf 19596607492)) (node (lf 121510330785989) (lf 1004393985764278284) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329415253) (lf 8117369107938839773192) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424633) (lf 8560181070686570725444) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 1080977171206242382) (lf 13221601413) (lf 13221601413)) (node (lf 2007225) (lf 11275305024) (lf 2007225) (lf 2007225)) (node (lf 778327) (lf 860288695306485802) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 765693303735009300) (lf 2105595) (lf 2105595))) (node (node (lf 5301723143) (lf 1116971880478769168) (lf 5301723143) (lf 5301723143)) (node (lf 47834057990151) (lf 1008919572671742010) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 7305793449980110340134) (lf 3178789) (lf 3178789))) (node (node (lf 963870385950048390) (lf 136351656640566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1695889) (lf 9150593983432754987092) (lf 1695889) (lf 1695889)) (node (lf 7449731119) (lf 1062977068226936936) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 1062977062656868400) (lf 3162451) (lf 3162451))) (node (node (lf 8486322021408760414342) (lf 954858784151683100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839151175) (lf 1044940126306500620) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543)) (node (lf 13087408144) (lf 9003056050843736145988) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 1080987067146436704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 105015708942384) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 6789203541226405904404) (lf 8658067577) (lf 8658067577))) (node (node (lf 26939175837705) (lf 8855446040869469945872) (lf 26939175837705) (lf 26939175837705)) (node (lf 15637995657) (lf 1117012562409111616) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 945864786217418822) (lf 16712016103) (lf 16712016103)) (node (lf 3211569) (lf 8707691958588081111082) (lf 3211569) (lf 3211569))) (node (node (lf 270351) (lf 16643981376) (lf 270351) (lf 270351)) (node (lf 120410953392339) (lf 860268901815189512) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 6272559592575707807752) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3178845) (lf 9002902918560800620594) (lf 3178845) (lf 3178845))) (node (node (lf 11745452171) (lf 136347495530524) (lf 11745452171) (lf 11745452171)) (node (lf 189124053745748) (lf 1004400583371014164) (lf 189124053745748) (lf 189124053745748)) (node (lf 2039929) (lf 8707529812508821061644) (lf 2039929) (lf 2039929)) (node (lf 1597498) (lf 8707908148962381332554) (lf 1597498) (lf 1597498))))) (node (node (node (node (lf 1204357) (lf 123156241842204) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 1117024657037197340) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817037) (lf 1062954525352886292) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284664) (lf 9002839847275296391180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5033517067) (lf 1008898685172187152) (lf 5033517067) (lf 5033517067)) (node (lf 1564855) (lf 95665833639982) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004410480989077554) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 8707745989688981749780) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 11678318638) (lf 10403094675) (lf 10403094675)) (node (lf 1053955576127045770) (lf 1008923970718318668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 1044946171204460618) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 1044936275599491120) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 123159664394326) (lf 4362346513) (lf 4362346513)) (node (lf 46734814781461) (lf 1044909887320481800) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 891787497708060680) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 8707755016679445807160) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73733) (lf 10939367488) (lf 73733) (lf 73733)) (node (lf 1378164162030886930) (lf 116559507521594) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725718491165) (lf 1004418176765280294) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 8707773006888699510796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42333143965709) (lf 79169132642320) (lf 42333143965709) (lf 42333143965709)) (node (lf 1728707) (lf 1080963973643763766) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 990896933730746424) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 8707854076080038838292) (lf 3277077) (lf 3277077))) (node (node (lf 1243039678521843716) (lf 11677564974) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1098993765584724050) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 945866977925742640) (lf 3244363) (lf 3244363))) (node (node (lf 1324114368627269638) (lf 11274813468) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117112149942421) (lf 860285394758287372) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681428) (lf 7231952413996934955016) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3375485) (lf 8117477227315245695044) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543577607) (lf 131952335093872) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 131952670539852) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 891817740988891178) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 7305676346494193844244) (lf 2105535) (lf 2105535))) (node (node (lf 11745239183) (lf 8265069165716397735952) (lf 11745239183) (lf 11745239183)) (node (lf 12027736550504384708614) (lf 116553870311488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1044942872669356095) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861))) (node (node (lf 3959644179) (lf 13825065018) (lf 3959644179) (lf 3959644179)) (node (lf 1974417) (lf 8265123247394833252438) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 1099008064269221996) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 9002839868166017318962) (lf 3293523) (lf 3293523))) (node (node (lf 128104447402121) (lf 4295442460) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804116164759) (lf 1098983321835044876) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798647) (lf 8707773004689676255240) (lf 7986798647) (lf 7986798647)) (node (lf 89619861815312) (lf 8707773038774536716358) (lf 89619861815312) (lf 89619861815312)))) (node (node (node (lf 1188959098322862084) (lf 92368640638992) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515577) (lf 131952670638192) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 107758515421232) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 7748434233061047418900) (lf 8658034801) (lf 8658034801))) (node (node (lf 10035244966473436872716) (lf 1080943083728535568) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1908873) (lf 123153624596544) (lf 1908873) (lf 1908873)) (node (lf 132506789388457) (lf 990900776048754758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309875) (lf 8707746001783609655338) (lf 3309875) (lf 3309875))) (node (node (lf 778255) (lf 14362001484) (lf 778255) (lf 778255)) (node (lf 120410819158163) (lf 105012487651336) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194345) (lf 7231790284410349322248) (lf 16175194345) (lf 16175194345)) (node (lf 3375457) (lf 9002920932959310135346) (lf 3375457) (lf 3375457))) (node (node (lf 1053937981793255562) (lf 1008919572671741980) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121131113) (lf 882782497342357516) (lf 8121131113) (lf 8121131113)) (node (lf 622659) (lf 9003056058540317540434) (lf 622659) (lf 622659))))) (node (node (node (node (lf 1204359) (lf 11275624524) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 95668786429998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718605901) (lf 1099000914557960212) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 8117450174931155845132) (lf 2056315) (lf 2056315))) (node (node (lf 13624254603) (lf 6715398548333900709904) (lf 13624254603) (lf 13624254603)) (node (lf 11806492703664705568816) (lf 8265096203806836424750) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 893029) (lf 1004413779524010034) (lf 893029) (lf 893029)) (node (lf 3260681) (lf 8560181044298291658772) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 1376332) (lf 14161207443) (lf 14161207443)) (node (lf 59928551710789) (lf 1117012562409111628) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 909834881834975280) (lf 3227973) (lf 3227973))) (node (node (lf 15033704592) (lf 123159932829786) (lf 15033704592) (lf 15033704592)) (node (lf 6241820693) (lf 1062924286098661384) (lf 6241820693) (lf 6241820693)) (node (lf 16577880243) (lf 1044909887320358920) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 9002956965054864048184) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630618117) (lf 131952334995520) (lf 4630618117) (lf 4630618117)) (node (lf 1089971177395601554) (lf 136350717116474) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123160135155924) (lf 1044940128051331110) (lf 123160135155924) (lf 123160135155924)) (node (lf 14020088513050675347548) (lf 8560280119092047478796) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9887797112474236461060) (lf 954842291477413904) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11953940561512599404548) (lf 5100798010) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1099000916973879352) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (node (lf 13893198023) (lf 9150666037728258162766) (lf 13893198023) (lf 13893198023)) (node (lf 13429788193594314358860) (lf 1044957723861254236) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3457357) (lf 1098989367538040880) (lf 3457357) (lf 3457357))) (node (node (lf 127005338443943) (lf 123156577386524) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206549) (lf 882782499154460684) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320661) (lf 8117396129536604045320) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506557) (lf 8117513256112264724548) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (node (lf 65424633159703) (lf 1117005968560816206) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821469) (lf 1004418177033715754) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 882786895388868628) (lf 2056383) (lf 2056383))) (node (node (lf 13892706439) (lf 8043735258429244735504) (lf 13892706439) (lf 13892706439)) (node (lf 15503909063) (lf 136347495530560) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 1062957271447494724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 1062942977795948586) (lf 3309863) (lf 3309863))) (node (node (lf 119857170497674) (lf 1015866) (lf 119857170497674) (lf 119857170497674)) (node (lf 63227757764691) (lf 1117015861212676192) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 6567671468958578475016) (lf 16040911023) (lf 16040911023)) (node (lf 3211609) (lf 8560172053591711318066) (lf 3211609) (lf 3211609))) (node (node (lf 127554691580040) (lf 119852807749660) (lf 127554691580040) (lf 127554691580040)) (node (lf 1108007568553853078) (lf 860280997248581652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 9003001974662858768392) (lf 16712130775) (lf 16712130775)) (node (lf 1008895936393117712) (lf 9003002008747719229510) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 145136608681988) (lf 954842291477118992) (lf 145136608681988) (lf 145136608681988)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 111057050353712) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 7305739396888977145876) (lf 8657969217) (lf 8657969217))) (node (node (lf 9731940489) (lf 12214255644) (lf 9731940489) (lf 9731940489)) (node (lf 58829174317131) (lf 954876376337989708) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803241) (lf 1062958376529264710) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 9003074050948594499626) (lf 3522871) (lf 3522871))) (node (node (lf 1319055) (lf 16643981388) (lf 1319055) (lf 1319055)) (node (lf 8929206034056162730178) (lf 882810539452432392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17248952553) (lf 8707529810309797806088) (lf 17248952553) (lf 17248952553)) (node (lf 3514795) (lf 8560280139982768406578) (lf 3514795) (lf 3514795))) (node (node (lf 1941645) (lf 981901273039798300) (lf 1941645) (lf 1941645)) (node (lf 121510733439179) (lf 1004411578487455764) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034745) (lf 990868890009862156) (lf 8658034745) (lf 8658034745)) (node (lf 14362632278) (lf 9003074078436385194076) (lf 14362632278) (lf 14362632278)))))) (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 1008923970718318620) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410684874907) (lf 945837291984273428) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 7305712370893166362636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11342520453) (lf 783718703803252752) (lf 11342520453) (lf 11342520453)) (node (lf 11585104751532957909018) (lf 95665833590830) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 127556167467056) (lf 1925283) (lf 1925283)) (node (lf 141303889133792) (lf 8707691946493453205524) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1543675923) (lf 14227767324) (lf 1543675923) (lf 1543675923)) (node (lf 99740291233316286277107722) (lf 963886874261880908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 945866985240674378) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 1044932977064558640) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 13825441870) (lf 1237135) (lf 1237135)) (node (lf 1744981) (lf 909801897895477256) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979)) (node (lf 3211625) (lf 7305793459875714990136) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 1116988373153112110) (lf 1597579) (lf 1597579)) (node (lf 62126769446929) (lf 1080959579355742254) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555767837) (lf 1004410480183771174) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 8117459182130410602508) (lf 8255332411) (lf 8255332411))) (node (node (lf 13624500363) (lf 7895990169053459496976) (lf 13624500363) (lf 13624500363)) (node (lf 565315) (lf 9150593962542034059310) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1062954527366152242) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 8707773011286746021908) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 15033761888) (lf 1220629) (lf 1220629)) (node (lf 59929625468997) (lf 131949717749836) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 1004423677276291154) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1098986069003108400) (lf 3211591) (lf 3211591))) (node (node (lf 2392164) (lf 15033401440) (lf 2392164) (lf 2392164)) (node (lf 51132995510293) (lf 666609717040283660) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 7305712368694143107080) (lf 2007157) (lf 2007157)) (node (lf 3309941) (lf 9003074058645175894072) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000343173) (lf 136347495530563) (lf 10000343173) (lf 10000343173)) (node (lf 2007219) (lf 123156577386560) (lf 2007219) (lf 2007219)) (node (lf 1826911) (lf 93464864096298) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 747678905225494548) (lf 1007711) (lf 1007711))) (node (node (lf 3154255887) (lf 79173159223312) (lf 3154255887) (lf 3154255887)) (node (lf 15369543813) (lf 123151745384506) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 1062940778772693030) (lf 3408159) (lf 3408159))) (node (node (lf 12282159239) (lf 116560447045686) (lf 12282159239) (lf 12282159239)) (node (lf 8781650092016033906830) (lf 9150566961834990714964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1098999268176199772) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 1044956066809086000) (lf 3457359) (lf 3457359))) (node (node (lf 6715398561535624495238) (lf 95661806960668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098995421161226388) (lf 945860934504169484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 7748515291257270468616) (lf 16712114389) (lf 16712114389)) (node (lf 3441023) (lf 8707854102468317904964) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 1008926174573494362) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1098983323848310826) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1044916484390125588) (lf 1958079) (lf 1958079))) (node (node (lf 26939175854093) (lf 8265105194513416765456) (lf 26939175854093) (lf 26939175854093)) (node (lf 13356277897) (lf 1117009263874179136) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803303) (lf 909835989198389318) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 7305739408983605051434) (lf 3408175) (lf 3408175))) (node (node (lf 10478164980977407000588) (lf 14630469696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102158438002440724053245970) (lf 134155384815679) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 8559919828922833928200) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359067) (lf 8117459203021131530290) (lf 3359067) (lf 3359067))) (node (node (lf 32438747488267) (lf 119852807847964) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120967253) (lf 801722101760671764) (lf 8120967253) (lf 8120967253)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943)) (node (lf 11677491246) (lf 9002956974950468698186) (lf 11677491246) (lf 11677491246))))) (node (node (node (node (lf 9518817189505810874372) (lf 10939269148) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 91277957943850287122169870) (lf 1080987063388209180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 1004423673115541524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 7748461250260765179916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2885787659) (lf 927833891879370768) (lf 2885787659) (lf 2885787659)) (node (lf 516155) (lf 1008901980485582894) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 134148203995184) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 7748515297854340235284) (lf 3260675) (lf 3260675))) (node (node (lf 5570453523) (lf 16107044892) (lf 5570453523) (lf 5570453523)) (node (lf 129207314768011) (lf 1117009263874179148) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266891) (lf 990902975072010314) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 909828284765110320) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 136353669906516) (lf 2214830097) (lf 2214830097)) (node (lf 5704933397) (lf 990896930509520904) (lf 5704933397) (lf 5704933397)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347)) (node (lf 3178861) (lf 8560172056890246201400) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1089541) (lf 10939367482) (lf 1089541) (lf 1089541)) (node (lf 63225878470707) (lf 100066833432630) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718556749) (lf 1004413778718703654) (lf 68725718556749) (lf 68725718556749)) (node (lf 138004951548122) (lf 7748542315054057996300) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 42332338626571) (lf 819734301314039824) (lf 42332338626571) (lf 42332338626571)) (node (lf 1614019) (lf 100059853570102) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 882806688410271800) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 8707809040083765051412) (lf 3522833) (lf 3522833))) (node (node (lf 1243039678521843730) (lf 100067235512366) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12249124504285601153092) (lf 9150539936938691559502) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930661) (lf 1062964968028889170) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342663) (lf 1044943972181000240) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 95668786282524) (lf 1368103) (lf 1368103)) (node (lf 134705007206611) (lf 860280996711710732) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 8560090965708674318344) (lf 68727597867093) (lf 68727597867093)) (node (lf 3449251) (lf 8707755023276515573828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 113260637421646) (lf 13221666949) (lf 13221666949)) (node (lf 16443187349) (lf 113260972589132) (lf 16443187349) (lf 16443187349)) (node (lf 778319) (lf 882810541734133802) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 6567806583544469602324) (lf 2105591) (lf 2105591))) (node (node (lf 5301985295) (lf 79173159321616) (lf 5301985295) (lf 5301985295)) (node (lf 12027736550504854511682) (lf 1117005965339246650) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 1004418178778546244) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7453367402570055188518) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 12214829110) (lf 1269787) (lf 1269787)) (node (lf 16175079631) (lf 1008922873085821012) (lf 16175079631) (lf 16175079631)) (node (lf 16175194347) (lf 1062977062656868447) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 1099005860212703280) (lf 3195219) (lf 3195219))) (node (node (lf 8486322024707295297670) (lf 1080959575597105180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038389123694614) (lf 1044912086343999500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147507) (lf 9002893888271801679880) (lf 8121147507) (lf 8121147507)) (node (lf 89619861569552) (lf 9003074065242245660740) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 1117015864165466208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13060808272824844976194) (lf 101161445556272) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067569) (lf 7231925398996240449556) (lf 8658067569) (lf 8658067569))) (node (node (lf 26940249612301) (lf 9150593946049359642640) (lf 26940249612301) (lf 26940249612301)) (node (lf 1908933) (lf 119855089664064) (lf 1908933) (lf 1908933)) (node (lf 15638257833) (lf 945864779774967878) (lf 15638257833) (lf 15638257833)) (node (lf 3244337) (lf 7305793452179133595690) (lf 3244337) (lf 3244337))) (node (node (lf 778273) (lf 1015872) (lf 778273) (lf 778273)) (node (lf 133605092925651) (lf 666607518017028104) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242032) (lf 666607514862911496) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3244381) (lf 7748542335944778924082) (lf 3244381) (lf 3244381))) (node (node (lf 15772016811) (lf 8322121756) (lf 15772016811) (lf 15772016811)) (node (lf 189124053827670) (lf 860288693830090772) (lf 189124053827670) (lf 189124053827670)) (node (lf 8121147509) (lf 9002677717688710758412) (lf 8121147509) (lf 8121147509)) (node (lf 548928) (lf 9003074068540780544074) (lf 548928) (lf 548928))))) (node (node (node (node (lf 1335429) (lf 131952334995484) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 136347764326428) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933496) (lf 7305793435686459179020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9597722763) (lf 1080956279210246160) (lf 9597722763) (lf 9597722763)) (node (lf 1564847) (lf 927837185985052718) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 891817741525762098) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 12215189558) (lf 12013707411) (lf 12013707411)) (node (lf 1053962173196812426) (lf 1117010363385823308) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1062950674377408560) (lf 3547567) (lf 3547567))) (node (node (lf 6509830161) (lf 131955757547606) (lf 6509830161) (lf 6509830161)) (node (lf 64327135158293) (lf 1044940126038065160) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 909801896485978120) (lf 16443662547) (lf 16443662547)) (node (lf 3408241) (lf 8117477220718175928376) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 13086851136) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 119858042454074) (lf 12282388627) (lf 12282388627)) (node (lf 105181121531399715726983244) (lf 990896932522786854) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658419804) (lf 9002920912068589207564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887580933094851559428) (lf 1080943082922786832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1613893) (lf 8855364996966898057270) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1044940129259290680) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 9003001981259928535060) (lf 3293461) (lf 3293461))) (node (node (lf 14295408787) (lf 116559910174766) (lf 14295408787) (lf 14295408787)) (node (lf 12322920488879339946054) (lf 8265123242996786741326) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429734148749317144652) (lf 1099000918718709842) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3260747) (lf 990902974870536240) (lf 3260747) (lf 3260747))) (node (node (lf 1324114369164140550) (lf 11274911772) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 134704470319253) (lf 860288693293219852) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 7305739390291907379208) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3391869) (lf 8560199085085080240196) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 9663905808) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 136350717116492) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 909832139498405930) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8560054943508725055508) (lf 2056439) (lf 2056439))) (node (node (lf 11745222795) (lf 8855364976076177129488) (lf 11745222795) (lf 11745222795)) (node (lf 98531217821735768159698950) (lf 119852807848000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1044942878508122180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 9003001991155533185062) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 15033172026) (lf 6107389979) (lf 6107389979)) (node (lf 16175079569) (lf 9150566962934502342742) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 1099008059235991647) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 7305793456577180106802) (lf 3342675) (lf 3342675))) (node (node (lf 128105521160329) (lf 136347495383068) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951430) (lf 1098955282677751820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 8560235080896750436360) (lf 7986667575) (lf 7986667575)) (node (lf 89619861864464) (lf 9002920943954426413126) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 1188959098322862084) (lf 783705503086903312) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524816023607) (lf 136350717149304) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 108864469516336) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 8117369114535909539860) (lf 8658034785) (lf 8658034785))) (node (node (lf 10035244966473436872712) (lf 1116971880747565072) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 127556637982856) (lf 1117024657037197376) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 1004423676470984774) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 9002893906963499352106) (lf 3408183) (lf 3408183))) (node (node (lf 86441664369572614215221262) (lf 14630469708) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605361377491) (lf 74773166424072) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 7748299118475156291592) (lf 141303419347177) (lf 141303419347177)) (node (lf 3408225) (lf 8117513246216660074546) (lf 3408225) (lf 3408225))) (node (node (lf 1400973) (lf 1080977167783411740) (lf 1400973) (lf 1400973)) (node (lf 104575551798932480008470554) (lf 1004410478975811604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 891789696731316236) (lf 66528306077753) (lf 66528306077753)) (node (lf 1597516) (lf 9003074072938827055186) (lf 1597516) (lf 1597516))))) (node (node (node (node (lf 1335431) (lf 116559507521603) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 95668786528302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398229021) (lf 860285396503117862) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615731) (lf 8560172032700990390284) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476787339) (lf 783705503892357136) (lf 11476787339) (lf 11476787339)) (node (lf 11806492703664705568800) (lf 8855392014166615818286) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 945860937054306354) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 8707754996888236507156) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 13825802318) (lf 12013756563) (lf 12013756563)) (node (lf 42336231399437) (lf 119855089664076) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1098989367538212938) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 945863679390810160) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 136354072559706) (lf 1368227) (lf 1368227)) (node (lf 7852433477) (lf 1098983321566609416) (lf 7852433477) (lf 7852433477)) (node (lf 16846315731) (lf 1062924286098276360) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 8560280143281303289912) (lf 3539313) (lf 3539313)))) (node (node (node (lf 172037) (lf 136347495456832) (lf 172037) (lf 172037)) (node (lf 1515699) (lf 11274911808) (lf 1515699) (lf 1515699)) (node (lf 123160135155924) (lf 1062954526560845862) (lf 123160135155924) (lf 123160135155924)) (node (lf 14020102025498824900700) (lf 8707854071681992327180) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731940491) (lf 963849490866372624) (lf 9731940491) (lf 9731940491)) (node (lf 11953940565910645915652) (lf 116553870213178) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 891820491177246788) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 7231889380094826070054) (lf 3473693) (lf 3473693))) (node (node (lf 5838659603) (lf 136351119769646) (lf 5838659603) (lf 5838659603)) (node (lf 16040714443) (lf 8043744303011894837332) (lf 16040714443) (lf 16040714443)) (node (lf 16175177963) (lf 1062970465587003455) (lf 16175177963) (lf 16175177963)) (node (lf 3490125) (lf 990907372917112880) (lf 3490125) (lf 3490125))) (node (node (lf 100616656707719) (lf 131952670539804) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470204565) (lf 891817738975625228) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114419) (lf 8560117987306438590472) (lf 16712114419) (lf 16712114419)) (node (lf 3539325) (lf 8560235113882099269700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4765048839) (lf 9664151568) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 113260972965966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 990896932791222314) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 891794094777827348) (lf 2023663) (lf 2023663))) (node (node (lf 13892968591) (lf 8265096187314162008080) (lf 13892968591) (lf 13892968591)) (node (lf 14430036103) (lf 8322121792) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551800420) (lf 1062972120760156228) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162411) (lf 7453286339975785627690) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 622656) (lf 18143888187405) (lf 18143888187405)) (node (lf 63228026216531) (lf 1117024657305698416) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 6789032397843495747592) (lf 16040714415) (lf 16040714415)) (node (lf 3227993) (lf 8707746006181656166450) (lf 3227993) (lf 3227993))) (node (node (lf 1044936279962468488) (lf 131948912050204) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9076798001593970114710) (lf 1004396185324437524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 8707908112678497615880) (lf 16712130743) (lf 16712130743)) (node (lf 1080953530431176720) (lf 8707908146763358076998) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 92918464454791) (lf 1008885487810871312) (lf 92918464454791) (lf 92918464454791)) (node (lf 136901614297257) (lf 95661807058990) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892547) (lf 115461539381296) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 7453313349478921994260) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805715085) (lf 475164) (lf 10805715085) (lf 10805715085)) (node (lf 58829979639883) (lf 963883575726948428) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145129) (lf 1062958370959122502) (lf 16175145129) (lf 16175145129)) (node (lf 3211577) (lf 882803388063301680) (lf 3211577) (lf 3211577))) (node (node (lf 1564833) (lf 1015884) (lf 1564833) (lf 1564833)) (node (lf 8043744303020015894674) (lf 882780300131205128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 9002677715489687502856) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3162467) (lf 9003001997752602951730) (lf 3162467) (lf 3162467))) (node (node (lf 15839084684) (lf 1008922871206674460) (lf 15839084684) (lf 15839084684)) (node (lf 138003542139091) (lf 909832138022010900) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121032761) (lf 1044912086343614476) (lf 8121032761) (lf 8121032761)) (node (lf 14362894422) (lf 9003074085033454960744) (lf 14362894422) (lf 14362894422)))))) (node (node (node (node (node (lf 90119) (lf 1597564) (lf 90119) (lf 90119)) (node (lf 25841409253391) (lf 117656066375708) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675210) (lf 1004418175557320724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 9002812825677532119052) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11342585993) (lf 92368640884752) (lf 11342585993) (lf 11342585993)) (node (lf 11585104751532957843482) (lf 95662612414510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 127550328922160) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 9002839851673342902292) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 14362001436) (lf 1812111379) (lf 1812111379)) (node (lf 99740291233317385788735498) (lf 981901273039798348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1062947375842476080) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 117661971955796) (lf 1564823) (lf 1564823)) (node (lf 6241820755) (lf 1004413776705437704) (lf 6241820755) (lf 6241820755)) (node (lf 7986896947) (lf 7453250292487068925960) (lf 7986896947) (lf 7986896947)) (node (lf 3260777) (lf 7453367412465659838520) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 1369155863667154990) (lf 1116988376374771758) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 68725987057741) (lf 891817740720455718) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255135803) (lf 8560181039900245147660) (lf 8255135803) (lf 8255135803))) (node (node (lf 7453250302387237781643) (lf 8264925050528321617936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 581699) (lf 9150666020136072118318) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1062972119552196658) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 9002920916466635718676) (lf 3408145) (lf 3408145))) (node (node (lf 46731190509587) (lf 16107503728) (lf 46731190509587) (lf 46731190509587)) (node (lf 51132458639373) (lf 136347764326476) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 1044950575089516626) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 909835981346619440) (lf 3227975) (lf 3227975))) (node (node (lf 19596607492) (lf 136355548954736) (lf 19596607492) (lf 19596607492)) (node (lf 64327672045589) (lf 1004384090159480844) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 7453286321284087955464) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342709) (lf 7453376426261984362564) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13221568645) (lf 10939760716) (lf 13221568645) (lf 13221568645)) (node (lf 16443138197) (lf 131952670539840) (lf 16443138197) (lf 16443138197)) (node (lf 794719) (lf 860285396771553322) (lf 794719) (lf 794719)) (node (lf 909407) (lf 7231871355800711905300) (lf 909407) (lf 909407))) (node (node (lf 5301739535) (lf 1008885487811264528) (lf 5301739535) (lf 5301739535)) (node (lf 1026937276495052932) (lf 136347495530554) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 1004413780731969604) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9002812839971183280166) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 123157516910646) (lf 14429642887) (lf 14429642887)) (node (lf 1843407) (lf 981901275321548884) (lf 1843407) (lf 1843407)) (node (lf 7584210991) (lf 1098999263142862940) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 1062970465587003440) (lf 3490127) (lf 3490127))) (node (node (lf 8486322024707362447522) (lf 95662612267036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269653250196) (lf 990868890211549196) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 8117450172732132589576) (lf 16443547861) (lf 16443547861)) (node (lf 3539327) (lf 9003002007648207601732) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (node (lf 135801968320663) (lf 1117012565630582874) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 1098971775352168490) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1062930883168043028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 26939175854089) (lf 8855401004873196158992) (lf 26939175854089) (lf 26939175854089)) (node (lf 1908935) (lf 116556554731584) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 909835982755938374) (lf 16175145191) (lf 16175145191)) (node (lf 3506479) (lf 7453313361573549899818) (lf 3506479) (lf 3506479))) (node (node (lf 10478164982626875768844) (lf 15033172032) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 102158438020455122562727954) (lf 860264503768612872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084153393) (lf 8707493781512778776584) (lf 70926084153393) (lf 70926084153393)) (node (lf 3391835) (lf 8560181060790966075442) (lf 3391835) (lf 3391835))) (node (node (lf 1342130966160039946) (lf 123151745384476) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1549304248956272724) (lf 860285395295158292) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871)) (node (lf 13087653934) (lf 8560280153176907939914) (lf 13087653934) (lf 13087653934))))) (node (node (node (node (lf 1106053) (lf 10939367452) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 1117015860944044060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 1044940126843371540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 8117396131735627300876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5033271307) (lf 954855489643642896) (lf 5033271307) (lf 5033271307)) (node (lf 516151) (lf 1080959575597252654) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 82814444134824463330082835) (lf 16643981340) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053962173398212802) (lf 116556554731596) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 945857082320945200) (lf 3473729) (lf 3473729))) (node (node (lf 4362346525) (lf 14228095060) (lf 4362346525) (lf 4362346525)) (node (lf 51132995625029) (lf 990866691188293640) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395719213236274) (lf 828737101985349640) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3244397) (lf 8707746009480191049784) (lf 3244397) (lf 3244397)))) (node (node (node (lf 872488965) (lf 123156241842234) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873746) (lf 11274813498) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 51132995575837) (lf 945860936248999974) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727732084845) (lf 8117477196528920117260) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 42333143932939) (lf 7822239221555506102288) (lf 42333143932939) (lf 42333143932939)) (node (lf 1630403) (lf 954863182198292534) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 891817741928415288) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391763) (lf 9002956945263654748180) (lf 3391763) (lf 3391763))) (node (node (lf 1243039678052057092) (lf 11677417518) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12249052438445024641036) (lf 954876379022393422) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930637) (lf 1062972121699680338) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 1062958370958917680) (lf 3162443) (lf 3162443))) (node (node (lf 1324087980348203014) (lf 100066832859164) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 121510330785941) (lf 105012756086796) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 8707664918298619166728) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3187075) (lf 9002902928456405270596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 1080987066810892384) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2007189) (lf 116559507521612) (lf 2007189) (lf 2007189)) (node (lf 1843423) (lf 882798991828877354) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 6789167512429386874900) (lf 2105583) (lf 2105583))) (node (node (lf 9731956875) (lf 7822347307946563190800) (lf 9731956875) (lf 9731956875)) (node (lf 12027664488512300269574) (lf 1008922871206674490) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 990899676537126980) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941))) (node (node (lf 3959660571) (lf 524346) (lf 3959660571) (lf 3959660571)) (node (lf 1974497) (lf 9150666041026793046100) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 1099005865245966440) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 1099008059235991600) (lf 3227987) (lf 3227987))) (node (node (lf 101716168335497) (lf 1116988373152940060) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116164807) (lf 1062954524816015372) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 8560181037701221892104) (lf 8121147479) (lf 8121147479)) (node (lf 92369916657680) (lf 8117477228414757322822) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 123156577615968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 107756703440944) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7305712375291212873748) (lf 8658067553) (lf 8658067553))) (node (node (lf 26940249612297) (lf 1008885489690476560) (lf 26940249612297) (lf 26940249612297)) (node (lf 1613961) (lf 1080987063388209216) (lf 1613961) (lf 1613961)) (node (lf 136905372803301) (lf 1004418178912763974) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 7453367404769078444074) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 13825065036) (lf 221199) (lf 221199)) (node (lf 118211795902611) (lf 860278797419986952) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323209264) (lf 6567707497755597504520) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3277149) (lf 8560199075189475590194) (lf 3277149) (lf 3277149))) (node (node (lf 15771984011) (lf 954876376337989660) (lf 15771984011) (lf 15771984011)) (node (lf 189124053827668) (lf 828743701672427540) (lf 189124053827668) (lf 189124053827668)) (node (lf 8121147497) (lf 801717702841729036) (lf 8121147497) (lf 8121147497)) (node (lf 1597504) (lf 9003002015344788996178) (lf 1597504) (lf 1597504))))) (node (node (node (node (lf 1597573) (lf 10939760668) (lf 1597573) (lf 1597573)) (node (lf 855780147877691534) (lf 819750800967778350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 7453367388276404027404) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403029131) (lf 1116985076229275664) (lf 10403029131) (lf 10403029131)) (node (lf 70922862534705) (lf 1008901980485681198) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 1004411580500721714) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 7748524305053594992660) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 1376314) (lf 14161191059) (lf 14161191059)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1098979471933243440) (lf 3178821) (lf 3178821))) (node (node (lf 6510092321) (lf 136353804124246) (lf 6510092321) (lf 6510092321)) (node (lf 6241820741) (lf 1044909887320743944) (lf 6241820741) (lf 6241820741)) (node (lf 16443662515) (lf 945830694041813000) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 8707773031077955321912) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 113260637044800) (lf 1409392645) (lf 1409392645)) (node (lf 16308953267) (lf 123156577386554) (lf 16308953267) (lf 16308953267)) (node (lf 105180088500219139439820828) (lf 990883183862710310) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14020102025499227619420) (lf 8707809035685718540300) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9887797105876965343236) (lf 1116971880478621712) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11953940565911115702338) (lf 8855392018564662329398) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1062954527768805432) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8707908119275567382548) (lf 3326229) (lf 3326229))) (node (node (lf 14295408773) (lf 117659421818926) (lf 14295408773) (lf 14295408773)) (node (lf 12322920488879339945998) (lf 9150593980134220103758) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408012) (lf 1044956072647655516) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342667) (lf 1044946171204288560) (lf 3342667) (lf 3342667))) (node (node (lf 100617059377319) (lf 113260972589084) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206597) (lf 828739303625916428) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781798484) (lf 7453313342881852227592) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3416479) (lf 8707773037675025088580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 11275468816) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796951) (lf 11275305036) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1004413778987139114) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 8707628896098669903892) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 927820696397660176) (lf 13892706443) (lf 13892706443)) (node (lf 14430101703) (lf 123151745384512) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 1044942872669577284) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 882798990016774186) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 16107044922) (lf 14698111123) (lf 14698111123)) (node (lf 131956429406352) (lf 9150593984532266614870) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791)) (node (lf 3539287) (lf 7453367409167124955186) (lf 3539287) (lf 3539287))) (node (node (lf 101166412513416) (lf 5100797980) (lf 101166412513416) (lf 101166412513416)) (node (lf 999917328870719638) (lf 860278798225293332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 8560280116893024223240) (lf 16712130803) (lf 16712130803)) (node (lf 89619861962768) (lf 8560280150977884684358) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 145136138895364) (lf 79169132396560) (lf 145136138895364) (lf 145136138895364)) (node (lf 171531867521081) (lf 819750793988456494) (lf 171531867521081) (lf 171531867521081)) (node (lf 1876131) (lf 108858027065392) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 8560090972305744085012) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731956877) (lf 1376284) (lf 9731956877) (lf 9731956877)) (node (lf 1663051) (lf 131949717749824) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1044943978019749958) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 9002920928561263624234) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 15033172044) (lf 1319067) (lf 1319067)) (node (lf 120410953375891) (lf 860285394489851912) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 8117233999950018412552) (lf 16175177961) (lf 16175177961)) (node (lf 3473761) (lf 8560235103986494619698) (lf 3473761) (lf 3473761))) (node (node (lf 1941675) (lf 1117005965339246620) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357961242) (lf 891817739512496148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131065) (lf 909804095509233676) (lf 8121131065) (lf 8121131065)) (node (lf 13826023502) (lf 8707908158857985982556) (lf 13826023502) (lf 13826023502))))) (node (node (node (node (lf 1597575) (lf 123156577935456) (lf 1597575) (lf 1597575)) (node (lf 35737416622097) (lf 927837192024866862) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725718605853) (lf 1004400584578973734) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615723) (lf 8707745985290935238668) (lf 8389615723) (lf 8389615723))) (node (node (lf 13624270987) (lf 783705504295010320) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705503264) (lf 954858786836348974) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 958565) (lf 990896933328093234) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 9002902902068126203924) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 14228455508) (lf 14161240211) (lf 14161240211)) (node (lf 59929625469003) (lf 1117015860944044108) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 990899676335603760) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 14630748250) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 1098953083654496264) (lf 5704818709) (lf 5704818709)) (node (lf 16846315699) (lf 1098953083654111240) (lf 16846315699) (lf 16846315699)) (node (lf 3424627) (lf 8707854095871248138296) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 10939760704) (lf 4630683653) (lf 4630683653)) (node (lf 12416606357) (lf 113260972589120) (lf 12416606357) (lf 12416606357)) (node (lf 15034196186) (lf 1098983323579875366) (lf 15034196186) (lf 15034196186)) (node (lf 1056891) (lf 9003001976861882023948) (lf 1056891) (lf 1056891))) (node (node (lf 9731940485) (lf 1008885487811166224) (lf 9731940485) (lf 9731940485)) (node (lf 97926681115943859833552900) (lf 131948912050234) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 882796790993518630) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 11677958190) (lf 5838921751) (lf 5838921751)) (node (lf 13893197967) (lf 9150548947436481200212) (lf 13893197967) (lf 13893197967)) (node (lf 16175177957) (lf 1062970471157170268) (lf 16175177957) (lf 16175177957)) (node (lf 3539277) (lf 1044950569250865200) (lf 3539277) (lf 3539277))) (node (node (lf 127005875314855) (lf 136350717116444) (lf 127005875314855) (lf 127005875314855)) (node (lf 1098999269653364932) (lf 891789698409218060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 8707691939896383438856) (lf 16443662549) (lf 16443662549)) (node (lf 3359103) (lf 8707809066472044118084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9597689991) (lf 9664200720) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 1008922876038611028) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564941984) (lf 1004423674591936554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 909808493555744788) (lf 2023647) (lf 2023647))) (node (node (lf 7600842263877932630150) (lf 8855391997673941401616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8486466157489704943750) (lf 1117005965339246656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 1098986074036666436) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195179) (lf 8707664936990316838954) (lf 3195179) (lf 3195179))) (node (node (lf 51129237020685) (lf 13825065024) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 105012756471820) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 7231754255613330292744) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277145) (lf 9002893911361545863218) (lf 3277145) (lf 3277145))) (node (node (lf 1044936279962468488) (lf 136347495432220) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272597) (lf 105013292957716) (lf 6510272597) (lf 6510272597)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279)) (node (lf 89619862355984) (lf 9003056051943247773766) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 11342520455) (lf 1080943082922541072) (lf 11342520455) (lf 11342520455)) (node (lf 16711622825) (lf 95662612365358) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 120959097602096) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 7748461254658811691028) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715081) (lf 524316) (lf 10805715081) (lf 10805715081)) (node (lf 99740291233317385855918146) (lf 981897974504865868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016041) (lf 1098987173548294214) (lf 16712016041) (lf 16712016041)) (node (lf 3277113) (lf 891810587452260400) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 116562057658446) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 891817738707189768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 6789149491433807593480) (lf 1990771) (lf 1990771)) (node (lf 3195235) (lf 8707908135768241799218) (lf 3195235) (lf 3195235))) (node (node (lf 1433647) (lf 1080980466318344220) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 909808494965243924) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 1062926485121531916) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 14631329882))))))
set_option maxRecDepth 524288 in
private def p29224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a3a5c7af0e9519263e386488eff1f0c324477d8f8a1922364c7bf0c91163e3cf858e88db1dfc23646c78efa11b2361c78108d905d636381748d5f1b240ba46958d8605d2087c6af021d003634a800c8d231a44006468d8d1a0032343c687001906ae24b81aaa22b01341dc82c6850b0a341424287851a0a1a1fbc44907ed0f3622583cc866b113419a4339889a0ce2180c2a906010c16154830485ff0aa417f436785560d9a802c39f200943fe15690fea1af067486b5007855a401a86dc19f21b5436615990d8a227065485250738cfa41ca85bc50f216d422e158908aa1231684848507b856241ea888c49b20bd420e1589082a0e30a9c83850578096415a83cc45120f1412614a904884330a5410c434588aa0d12203c451080d0b1e15682c6862f0ac418b431185620c42187c2b1061d09ae149826a84df0a4c1374271852609c20e5c19d0395071e0ce81c6839b06740e6438385660e0a1bec2b306f907160ce81c487bb114c1ee43db88a60f6a1ecc45307b109a6149826884db0a4c136501581aa405211dc1a1047507ce0cf81f285bf0abc16f431385620c4a18ac2b106290e06159838087ab114c1ea43d788a60f5a22fc44f08bd103e228840e88171144205440988a21022206c451081943e615790f886f70acc1bd505388a6414a82dc29320b514ee0ce853aa0470134811510f8f4216d210dc1c50396132c10d510d842e036406980888d8b1b140ba510b807e0af237bc7ad0ded40fe81f8230a20b44142da51098aa615f2883c5b5057a441638f87a4a2071ad43d2510180ca43dc0e450ff89560b1a87ec06300d60bd287dc667042a062a87cc06b099e0b7a87bc0d901aa00aa15ec2a5057943d61c583a1073a3a321bfc2b306fd43ce1d0839d1c8d43c60c7814f02c11b0638a86c093270f941f08992a1df153c2a6848a8f571eb43d550ed923209d448a50eb898e1402874c063008a022271ac31b065238d27e0ce95071a3f02873c2a5007e04bc85782bc86ff16841bf50e585660ab41e250e388a6178c16d83daa1c3114c80c90d70bc60f6a7a1cf251cd20e4c7a1437f82420dfa86fc2f506760b7a86ec97b016621ba86dc2b10a42122a370c7070dc1436608b8380a1af018c0e5437b88a2114c1bd50d5899a132c3334a9184462a42869c2b3022e0dfa868c2b306fd433e25b8057219b137c865c07721931e2434ec7710d391e4e0ce84c7038d1b8e3c986e2a18f0314107421d852a0872862c49309bd430e10c90bf8ab6155c24543eb87960faa15cc2a5057138f604681e886830bd41a082de9c5f38bc85f8e1b063638f285fce2f217e0c6470f50c189260af285fc31f1c5f38cc71783251c2d42f632a864b0c2d42ee190831d1f8942e601d90b4a16f024c0f450b589320afa38fc7710e3d42ce085803d072a4154858d04f025d1ad63b886b4a15f1c8435bc7070d6d42b619283271acd40662679018a157151c1488223018a0832854c7b50f6e1e52853c67105394296223867908b1428e24b90a18066069a84fc6dd0d95427637786b0a1370abc22a845305bd4266302860d0ccd425e1d0812ea12b024c0f346ef8f5e1bba849c49f09363f32848c1210705423e1ef8970a0e70a2c839508d806a0aea033c2af00ce037416f498f87be263a845c09b0621422638490878f821b8a842c7750d771edc35d41c9833a0722841c09b062540660ce9018a1031474189830f004618a4245507f82de03ca83ec15107f141ee04d8314a0f318a41b8840aa0ef111c0cb907308b241d638887798ef61de2839c197054141c625f805d05a541be0d3906d80ea41ae36686998f621a62834c0fb018106a636581a88c330d641df46158c32193430a45378a6e419e3c786cea0cb18cc1958538a0c71a2438b50618c660e9c2db505f807206aa82ec5050a691e3e3d4878e8d1f1a3c3d185b6a0b7179c0a4826c8e5f1cbc3d78716a0b31cbc3d786caa0af121c23982c6a0ab127c0d550538bce05241ec46a781ea1ed43db86a6a0a304c4827c6d10d671e4435946a18e5e1ebc350504d8c02181c33340bb82be0cac05d504b82f605e410e865d04dd41262a9821ca08f0ac4823453b898e074412f8069039514de29d84630a6d411e29080a50625411623484dea087119c26e5041822604440c5503f8dde1ebc3d0503d852a086a81dc4550aba0d1281cc2e11ca540de2c182308e571dc439547938f821e4a391c7af0e5d1a263448722a06b0004819c4b9036540c639187af0f051cee3cc873aa0470ab481146dd8f5e1b72349c72b09be1a4c3c447318e4a1cc2817c5070a0a3bba3a8c68f0ea11e1625b82d08d171a2c3c2502d89be11a42d747258d161c92815c2e11db140a62f98e008de317cc26f46d98db21ec437850278a721cbc3d7878ca04b1ec436c5023895a0ef41634217852a085a810c6d90f621b7a36bc7af0dad1aa63bb87990d51407e0a18147005540760a281410055406e062821f01e9406603581caa02f1c043e087b2853f0a2c14f408180fa020401550158ca6193c0f5821aa0270f941ef8996a02340447c5831d1f29404619083271f0d403e8078f9706523e1a807c323063a3e3a806c221044a2272805c06500d2062a804c221044a22a2803c04b058d40161c483971d51400e152839f05714006019803d0072355a7ffc1970539) (ReplayFast.packedGroup 6 0x48b6247922b8aca14d2351c6a30d9d48a603b805705c2309a912c6cd0d161b3c3c784950aca4892913c12f209e1dea912c53508ce136a911c4b72443015c169521f807a4876097904f034d486e32986610c2d486625b90c4a42f16340868364a42b194c3308612a427069c2da92118f021b42907c5830b6948362ca90d8a417194c330860ea4130a4c14a920780c607128d9c5472365481614686230d91480e33d8193044a4532900c04123ff0adc8aed15d034d47f60cf819d043147ee1bc83dca3f319fc27d857c8b37167c2cd51f78c4618e211cc2390246165412851a1805643dc8d051f5807a068a8f9c0b3031a058a8f8d03d043a07b40dd848aa3df193432e857ca3db01dc8f5d06b034d47a606780d10055479e89582a0a3cb053c3118284a3c7175409f825ca3c310cc8a151df8daa1b0a8eec52f1235476e25082bca1bf437c31e51d9a03e0f6a8ebc5d104b947561d6840ea3a7474c7d185f71ff9474e2f985fd1f4947460a483dc922310544884fe98c4243827d9ce2f0f8a3ecc1948fe8a39f047c08d818aa39b0dcc21f51cb884e10a42098a0aa3930dac1ea51c7a38e109c2158900a38f25f42148910a38b109c21484211405470e33886210836459a8e0c287053e45b6381870aa24f065c89350a7886614bc336819122da429c870507f831a1aac35f907ea37f031c0c6916d237b1aa407951bb81b2070410e51b986d60f628dbc05503691d262ae8748a36b06448b651b3844615b28d8d1a302c146be8d78a0f08662c7a8d7c42b084e27aa8d6c14104d11d163a28776a35705241ed50e18cde43828d4d0f704391d2606e821c8d5f1abc3a451a78c9a193c8ce51a5a282058a8d1c6bf0e09450e0a786232286058a853c7770c86429a8d0c1eb2079467e345846ca33706dc10c82170cba466a8cec1b7043a466e0c2826ea3330dac829511781ba445a8cbc68b0e31465602590fea3271aec0b15123832e448a8c8c29f02c6463e35f8710a31b457415e518b8b2a434a3a1c7670e854626338914ca30f37ec6f983191bed461618e8f22a307177c333518185f2152c19b459b8b36199a8bfc54b041945f626f917b8d161b328bcd179064e0c8478d51799e3e0c7479a517786d6102c32a83d8a2eb1a1c0d45173829e058a8b8c671053d45be0c6854922db10ac3378458a2d7053c3118286a2d319c48b3c29f22cb18e48b1c7910e1541260db826f030a41228b0c1ad03b5457e0b7914ca2bb1b54390515b8c4e0be41fc5159a03a09ba8abc0cd0671455629f848a8f1b02fc05e802a8ba7103c206836b08851526311814f051a10ac3378191088e1dcc3ba87010d761e44143828502c2058c31c8637212a02342838583021202cc29a878d0dba1bbc36381e70462174c2a486c8a2a7089489151218a8a44828a8c21f018a45328a7c0490181453614f912b01e5452e2a38221225e45263ce856ca28f14bc336843302a2188417c863922660fe28a2c6bb0d89450e31c91418d821ef289fc1e303f944f603181c8a1c3438422c507fa0fe058a89dc4c7039144e62a28336a26f054420f91358c420fe2899c7070f7514e624d911120ce14e2898c65d07b544be0c7912d8cf60a7a895c6ab0e2144a6069903ca24f19f414f512582be3992891c67d053e41d683a8458a243031c19b511f8f2e15ba88ec163210a11623cec7130f39446e22c879b8ef21e6a88cc5532079445e2ae903c9e8743d47a151019b220e746cf50fb8ea21c72876c62107ed438631c90df8f221dd2370d1130d5203d2030c6e10d85017e02f80610315431e079856d0d5b1ab43ce50c380320222860c49d220d42ee16b83daa173031c07a50b581aa085a853c7970ad9425e2a98218a12b18dc24b8638a11b12740d45081852a43ea83ec2b121bd40b6248902c8437067410d5077852a430a832c03320dd41860ce9100a09706748704fc1a1ea3f0280dc031212d02ee01b80baa007125c8304fff892e41923e3c28b20ed1f1619190ba8f870ca485c47c1806a43023dfc291218d1ede87689288f6b0a2c85347b1854a42d23d7c2a521191eb628790948f53112483e47a382fa412a3c2c2a70f091e7e01e90548f330ac4840477b892a069a150c28b05410836148820c860f0aa418347718326406a22cc44708b10b3615382cc85a70a9c169425d851e0972107c291041d0c0e154830284170a44105476985163ffa14ec28b05390a6e145829a85330a2c14c42bb854a0aea38ac03f20050ade15282b6857f0a9415f436585560d92167c2a7059d0b4615382d085ab0a9c16a436185560d821b4c2ab06d10d8e155836287eb11241fa43f988920fe219bc44d066d1abe38a86ae8e271c5438946fb8e2a1bea374c7150dd11ab638a86ac82eb1dec0ba46bf8ef61afa39ec77b0e791d1e3bd87468e0f1dec3b446ab8ef61aaa006c70700191b5638386d48d3f1c1c34f46918ee21a423b0c7710ec11a963b886a48ea71dc43a947978f321e5a3a2c7990e89163e3d6858e821f1edc08747918f6e1ed23b3c7b70ecd1c0e3db87028d931f0436446958f821a523b2c7c10ec91d063e087408e031f0438047818f221e8a3b7c7910edd1d7e3c8875e8dff1e4437f476d8f521db2399c7a90e651bb63d486ec8d471ea4351475b8f621d6a37ec7b10df91bae3d886ea8d8f1ebc36346878f5e)) (q (ReplayFast.packedGroup 6 0x4c602b8385006201dc34c86cd026200c402b80770d361acc483925b247e32a4084812e879b0bb467283850ca605f41d883b7186a117c8be803100ae01dc34b86890e960f3469383cb02160b4c2348364879b12dc3c282d306660f2c5d48d211a0a0f3417c83e3133545f602b8c0f180612dc9324ce58ca619846724d3785a60d94678c7510e511d5e24a917d0ef504fe59f8c2919ee2dfc5fb813f185200c41c285bf18b10f364ce8413134504fe59f8c2917ee00c467b8661030e0f6c1c286530526183c67f84910be6265c4a5896b0baa04fc6788359247e0f3464a87570df648c48f14cf197ee33fc8598cea96b3236417783851852196c329817d0306198481191150766183c205845f24a634dc67b8cff19e233ac24885f30b022d6493087a6a44f124426f87870f022d662d7842708362d6269bc17d0ca6117c0c1865b081619843078c29030e0f6c92e8d371a4e0f2c9139250a4bb015c32986610c1e12dc92e8d3124cb0f2c16992638e5a498636a925f80661dea92ec4b7092217cc26f87830d121e14169833307962ea468282f91339494e0be865308be060c32d840b0cc2183c0c383db24a5496e02b80770d2e1a2425b890705a60f2c6985259892a137c92bc78b0d271b540d240af967e02bc177902311b20bb41d991150d25495683580768d27194c330860f02fa117c0c1865b081630a40c383db0d26494e5bf8b95173a2e345c485f3079649465ab841316a91a4e0548c29031205f4080925101d631d46428c7d1916015c25b83cb092217cc34982d2a4a3194c330860f10de489e1248c1c815f2cfc46c82ed167e30a40578c0f17ee0bbc5b5802f00ae2f7c24a80eb20dd41ee32982930cc241ea483c4910be6433a057c2ef0cc22cfc614818707b602bc5bf8b950ca61984483815f171a0edc1d58b9d0c1e2e242f983cb132d241e5ca86530cc2241c5c483b1173a183c91349078796241a057c0af167d48a622680cd02e9489e2f9890e9973216c13a885e815f30a414982951972073402880af006e01dc8ffc6990d9a1dea057c03719ee02bc03b846123d532e62588cb9015e33da83dc28119cb171430740af80ae0a9c01b838500ee1a5c34482d30796349c91f83b1015e328a65cc47b006e0e1462c8cb90da61dea65cc057006e1a7403b4c59852630fc64a823b0206489a61fc109244d2f162c19246815f0424057877b0263069c24f8d4e815f1b2c36986870d6a02bc09848d99852061c1498661052a0b1c0078011002600b40268047009607140e6847908f612c427681f3187e0c4c18a833306960fc41ed90d111b22e8c5e28bbd07960e344c348d98cc2061c1ed90d1052608ec67282a711b2303c5b58bdb17ce300c24a8057011a04348ba48d9a1a241ec15390d116e2316465c83cb071a02b446c507b854e02340d18cb90d962e2434483cb0599339667b8bf7192a33ac24a81090b1a0e340d3836719331d4c3694c3f852608ec0c38661187e3264154808f20f6339465c8cf718a6325424a850f034e0f6c36590d10d8e16346754ce585520a4c11d81870cc22dc45ca8b770a1e12541ed81a721a21b2c6728b88a0f70aa4149823b030e19846078bdb17ce125428783db034e43443658c0319cb16343634cb980ae0a4c11d8cb90d121a1c169810b021232761e490d1193932e636591f499332ff46728c5517063264153808d00ae042461e91f4987f2f2c5d18bbd17662f0c5b38bad054e042402b80930ef630f634886d2987708ec1284c358cb6060c1d883b7081530a614982951847133c03581cc983b30742fe85f71a9d307665a85f319712f5e27c860e97530a4c14a830f062211e400c81cc96df145483d4b3fa4522f5c5d48c23204630fc60e82ed1876125459f8c35073217cc2da87a70daa1dec01982ef16dd309e00c80c097532cfc61a922917ae47fc1938319175230a4024809b01822cfc61a91ff063230a41938ba9064a30f428a804103461b4c34e90830676309c07080fb16de015c03a51ff967e30d49148bd723160e8c92a518b808212848ff4c2f8daa069a59fd22917ae2cfc61d92511846128402081a70da61c7c9298041094248a45eb81870cc20f6c15e838507120e74617918b187d49561278c3ea4a72cfc1738c3aa4a3129c88a52418676411a59fd241185e134c9148bd7030e194c33083d924a2308c81183b9187e183c17085f30716309c1e58b3ea4a312540208389249f46340d35241892a134c9148bd70ca619841d79241222a308c02081a70da61c7c15e839d187e09342ca86170b91492625b82cca48348a45eb83af092a11cc86990d907f630a49208c230082069c369871f0082125415e82bb073a0c6c61f84a9187949060c3866105c20f6a914d24124524922926c3fb20f548a601e91f50da61a7492083850ca619841cf838d184630bc25685950496172430b82f124522dba920d241249700f485891f4a4930e8461f52478be60e842da524587520af291bc4ad246d16c636887810b61490e2ca85c8a46f0edc8034c1d8b0648dc60e5241821604246178c1d247f0a4c91ec1210b4208ea91dc5150a8148e62539006a46f0a4c2bf858104760484617513f815244fa91ac78f0a65082e2a3820b24671ba432452318b06042491882310de61ad4097523184ea48ba881d103025d48be09791030b69) (ReplayFast.packedGroup 6 0x15025d4cb3f015e0bec6148041034e1b4c38f82bd175233fc675824f17ed33ae2548393248633aa5d4c041034e1b4c38f82bd096e13741cf8b3f015e0bec5c68041034e1b4c34e8b8917522dac1ad85fd17d92ea62b08293052a2ea403181cd192b11bc64a4ba997522e72371c22323661b8c3df4d2b844a088c5444d27839a325623c854098eb30a41ad82f498a714548414ba989520a4c14a824d0b9211ec0e381cd00c607825ccc4dd0ac215025c6c041171a069a5c4c05700ed2d6601e91ec8d8703ac03a45a98b2a045c1da90d086b7073c90442fb86b630a417d8cbd19aa336425b85a916f600cc5ac81a68b5330a465e84b72412073c6388cab0aca17d40d2852ba2f6136a17dc35b185214ac2c1926905f633ec63a8c2919f649743618b890a0e326462942fba4d216a402082fb173248240e78cb7034e17d45c6c6cd0d16486217dc041096e160c1528057193a45f434486c7057a0aec16883a307220ccc17d8d3f1a5634541fd8ba88b5316a4934452b86b614ac6518041247e2e34693452b854a30a48468c9519f6010491f8ceb0b020e440d386cb0da61b4438f87810f821ec42db92650a561b1a846d26f247e16a46958041171b0e4492745a9808212dc15281a7211a1b4c366871f0d160af415d921909ba16a429486c686b730a41498b8d24d649bc1ad801b00c608ec2cb8cdf19fe2e7401a926c86b749bc1498295039a12c41ad923096b31b3434584dd0aca31c21adc293052a073423d823b022a48fc61491ff06b633ac5ac8bf6a3ff34ac6098b5980821dec1c9918c86b70a4c14a81cd08f608ec01084b108f20a94020877b0d961b4c36691ff0d121c7c345925d057a0aec26e8b890a520c4c5ac86c706660d6c166526f9852323c64a8ca500821dec25b86cd0d1613742b28c68a4db47fc0d3526b99aa353c6518041247e091c6938c0f0726493a5c6cb8d19aa49a69348b95185233dc02b80411a960a4c14a8c85034e1b2c36986890d3a1c7c03a87af01c203ac18d8bcb1a22026c93581cd001e0302935c4790962420c19982d0a4d301046a581a70da61c7c15d832906362f2c68892678086026c8345251811a02da5c6d25124ca2e34918ccd918e21594623cc5903492e366148041171a2e6467d9209039e32dc3bd86cd0d16310e2fe9218971b0104932925d171232645c68507188615946724b8da4ba2e24361857f0b1a2d625c4c04124ca311a5acc04105260a545ac8b89034e1b4c38f82bb057a0c941948385171a48c45b34b5980824994149829500c6073423c81a70da61b3438f868b09ba159463e82bb064a0ca463f924d175d1b0e02082a524ca2d64361526598520a4c14a84b1096e07340318b7ea4bb0c6c92dc041034e1b4c38f82baa4a70c6c82e52519852478c65e8cfb18eb010461481a70da61b3434e868b24a2159463a525185260a5426e84b1039a014403b523187f6026c1c08315003611e40e651ff806a32a28f1c057233f00cc8f6517d806604c2654c05724a9327601986cb0ef5326614a8c658a4202940f94c47834e1b3463c868b16e3159426e413196b21c82057cb3f18520a4c14a80af08de12342388473094e12b425581cd00a2006400d806303e608ec5b882c1026233fc6a78ca91aa6319415384b70066141c0d386cb0d121b1c169858d079243446984131852608ec14a81f3026232546518c47194a0a9c25b80330a0e069c36586890d8e0b4c2c08c9c82630a4c11d81870cc20f6c8688c9922fa04c41c58ceaa2fb17cc6044c998b0633dc693803307960e2c08681a719320d92690c6cb03492dc65ce8b9916fe2e545b88b770a0e0a9c25b8d058be6160c8cf84de99cb1dec62cd17b09b930d628386c6981312dc26f8b79a4c21e2a098ccf7192a33fc01985830be616d4908877a815f2cfc057813116f21984614818707b60a4c14a82c7001e004c0268047039a2dac5bf847b21a22e241e5838d16092de659f8293052a30240e282ed026202bc5bc82ef18692de61778b7904fe25ea604c2ed026202bc59f805100c630d46148b7f172a12dc3308653092a137c4bd87830c1e1a241d88c0905a530d6057813105da2cfc5ca8c2916fe19840c383db0be62e741d8897318130f2c5c44b79972a194c330861716f217f44bd4bc5827e25ca450c50f060504c60578b3f114204c25c1c22504462a1a450c2ed0ca605f433088a120464454307845f027d22861768c290066228491f8b83178a48fc329866119ee33ac1c68c590b2e183c67f85f312f52f1691f8057079601dc8ff8d269707300c1e58bf6914300cc61482ed11b222825acc6d50ef5236602b88b980ee1a6436681a29143194c3308cf717ee32540188c3f12360f844bd878784fe185a32dc8b911420884464413f92f60f8c4bb4131815e198459f8c29030e0f6c4b940af967e236417780af05da1984614818707b60e145ac813f02622dac5ca865b173a0ec41db8c3517122dac08583cb171a12dc1228b770b1a0d943a68725059a0ccc5d48b8307e6264232dc4b7092217cc26f87830f0e1d2c3c083cd16ee48fc5c483cb021616041b243cd89222f12098c2a711b20bb45ac83850cb6194c0be818300ae33941e68131181e2e8c60c84b7092217cc26f87830d121e1416983330796300c91f83ab17ce117c6048583244e1b1c20685032105))) (q (q (ReplayFast.packedGroup 6 0x45fa3cdc79b08b11d6e1f4875b0e3149ee33d85450326447e38782a08f371e6c2b7470fa23e1c3a93cc9370442258a93bd1630c6d49d601780eb23d747ac03d52738082441a938c117070549be229845124dd0dee2ca837aa4df045c1be4bc1856642425d5cbc121f22eaa936c45108aa49ae28a830ea323113c228843aa2bf10cc059818d0cda08948af9190a30f118415e51678ce218848b35179a2f2461a934cde31cbe0c7472d458b8b16188c11949119212244448552658cfe185a84ec1090b0604bc84e8232a32f465c26e5245892617f426f521d8922491a8e8c05d03650c16047832106091d4e82891108de71d4c37951b799e20d82664c35908223322617cc2f0ea946361a78442a04f17cc1f34cc9880e0fcc1908b0697db14541894be78b5e2f6e29784d8979f11e40e44bad8a420c525d1d17b034d07ce0f981fc816f023c19180b6967f023c2828b3e96ef12dc02b82d096d712e48db4b5f896e137a59fc32306052ae611e81e0955f42c48884a9f86520aea544c5e723a129e604785050646409c18149d1807200cc6af49cb87f64362496c2551769079602091da835f07940d786d9870a4312141c781079907960d783850d8601c46478bb917e2079412a8cab050600f43618c8f02124872141c49f0496337a0f2c03d021201c414181b0835f06bc0f24691893e160c0d382310dde1b2a0d8c6910d96069c232846104621b640d846918dae1bbc664428383ea2dda0f2cbb903ea31343618c8f17e2042403882950d220a0c0f2892d1512092c66f81fb0f3e33644e58a9f0d96063c31986ef248924b60fa8c4d16d601c2141c1f5189a2fc40388293052a0e84141469183ea31340388293052a160c141ccdf049632ac6388255040224b20f2c071052632ac12a8944835f1b0c0d78ba3073e1b0c5d981e5175a2cfc2508041034e1b4c38f81f7057e081e18d8bce83cb04245af84a100820a941cf81e5176a092c8c68bd283cb01c41448293052a09545578a791562069c1418201040e0794369869113a22ae402d818f22e21a5438441afa18a2f9c8628bdb073e06bc1ce8c18835f12840208071049607ec0d38bed18262f7c36582550a0e080436e86d7035e079a927c18f23212f6e0fa839f17b54916118823304aa0a0c8ffc163231e1ed28c6c4a1008246343cf4cb784aa32da8bec10d22f946262508d26a2fb16341b350c5894245f25f3c39f17cd423623282bca0d7064c8c44cc9836211a41184b998dae06ca361d23f1732128424f8cc919be091c5f8803d0d8647d436986b518070e340974b999732090c601839f22f9349e02081a699ff004c01080c0980701040d386d30e3e48fc6018389057906be00381ae8d87040c3614b9984862fc491f8cc921662e6267bc275125932a61ce83891a6131d629790c6985317d42da4bf7808246343bd4b9d873e0af25ccc24519bd2dde6268b6b840231c2182c3f3060914d6833853496cf2d9c01a802f17712d9e5bd803b16cd2cfe5d68c991785236625b84dc9173088c112893085f741ac8fa40af8b2a4342038cb3f015e0bec03888b911b2010425081a70da61a741498295098e0734028807705260a543c981d3049e2e7246cc293052a1e4c0e98c29197a2dec01988d8917301c41498295098e0734028879303a62dac5bd803311711b0e08586c296d70a4c14a879303a6131c0e6801b00a230a4250804116ee2dac5fb8b959952069a5bbc0410942069c36986b50d3a0e7c097810902161b0c03b8b768d870a4c91f823b0b2e34c2038c293052a131c0e6801900a2003c3c981d30d8601c424e8041034e1b4c38f869d00ee49145b5407196f631c424f8033034e1b4c34e8b9500e11b0e1498295098e07343c981d317321b0a5cac0e101d603045dc46c3893e2dec01981a70da61a7400c8051001e1b0c5ca80708d87127c5bd8033034e1b4c34e8c7100a21b0c5dc4ba9811a023c6268c9919852e661498295098e073400d800f173212748be4b99870a04e25cac0e101812dfe34e8b8885f702bc17d835b892a128466a42fb815e2cfc61482fb16fe335467b804117320d6c5ca8057034e1b4c34e8075190a2cfc1ad8b9501d607ec5e54b99985233dc329866117322e5402b8b59181e2ea41278610975332d414981e10f6d2e6602081a70da61c7c149829500c60734237847b24360af41c2839d0b92353a5bfcb3f015e0bec3298661173217ac63a8611095233fc14982950082069c5c686cd0d162dfc0378ba9096207840e34b7f98520a4c14a926516fe136c03185611a4d31d659f80af18e92ea602081a70d9a1a2c8624b99967e02bc5d4908d054a01040d386d30d9a1a7438f868b17321f041c283a923fe2e2459f8c2904922fda8ffcc2905260a548ff84b1096e07345fb9231801e006c09c51ff8b4a30748624b9985f601040d386cd0d160a4c14a926523fe018c0e6846f08f22e628ffcc2916fe17cc5c6508d834a1b343458b3f185202bc65e86f1896e1bc25d4cb3f015e0bec5d48385211a45f6020924ea11b02bc66f84a919ff2cfc61480af197a12dc2928293052a069436586d30d9a1b7434e868b09be13742b086730a8211e428a8517039a330c626805100c61eb45bd854700661b8c03a4ba9a4ae2cfc0578c29175232f425b84dd167e02bc17d8cdf0ac233ae25485c90902) (ReplayFast.packedGroup 6 0x1c6460b8c1b160e11445b78c011a761424328844f0cbe46541c2860f05c217cc4bd8bfb244e0c0c6064b0d8a1e07e45ee4719857e2e9c228845516362c3438c8c1b160e34ec2848495055211b43458b108e331c64586c5050a0e300418b8bdc8e3334ec5868c0706f61c641d8838517ea30341928495056e1c6c3c78c48962314245b88be2961b0afc5d38d3b161a2fd491b8c0d253a300418f83f308a6114458883cb05c22fea586c45108aa2c3458dd08b18012c3624a925c960f114c22885810b06301c5e08bea933717cc2d74735891e30d238cc3ad06f51ba629384d88d5f015483242bf857e49b415f83170c3302a40fe450d897201540d9443b875e49ba1afc31d05750c0e1d5835f0796301a165c44f08a20edc21d42bfa5160c0c15f8c0d05963002284c45308aa12e425b8bd921f22fea165c321183634ec328844f0cbe183c2f9861913d6105c58f42bf86060afc16585090a1a0c8494b461988a22c6a286c2bf06060b2c2848321252234ec2f9844f08a234d41f98b1708a611441f18b108a1334ec68f850d0be61422286c6510cbe183a284d2911a12113c229845105c233a41e58b5516ae104c58a444588a6115425c84b7185a43e467443058d5e0cda17ec45308aa12e425b8c2521f23302165c2bf060634ec328865f0c1e0b2c6638ce30be6111461282fd097217cc1cc849105520c12222cce30be60e6424882a908a6115487c8cc1096e0bf4182c3f3199a186439a857f0d8e443a17ec45113390b4687c82f48597197c18186510c1e0afc69d82d10be62c1c16542d19a760b4425c84b716090b4669d803b09260e5c94087170e46347c18287190d161c8434f8689054a197c328860f0cc60b2c2fc85ef0bfa32ec58681170c3211ec22282b309120b2436382d1188243f417a8045039e468489e42d1889e114483882d107c60bf44cd444596ca1b5c69d8445160a340c363850f0a12143432486e921360ba40288ba109ba01d485581b2961b113c2298451077e34d41f98b4107c62cf2583c03b0926113c2288469097212dc5828b0707460efc9408b4516961c7420a9288960f00ec9378385220a4a02582c45308aa310487c8d0285970c9c01d8493054a11441658d1f072e4a0438b8723060a1b1c58d873588a6115417e928716651866229845124e10c16229845108d615fc18292711a690b2e01d8493089e11441d192810e3a1e0416583bf168a2d2c20a85b885970e8c249845308a2045c1c1857f0b690afe1818d3b08a611446878d4909220afc1c282cb0e6a334430c8d250566424465085830be6441a30ccd0f06060afc69d8d490596186439acd3b1a921244328865f2522349430785f30cb2114c22a835f079633d487c82e518722e4402a90cc86bf114c228845516aa2ccc17c8b1485970e1432c8001000a00ec0178cd117224a441728d2519ea16041e58d36857f0afc01d802f19a20bbc5c842bf9a9249bc69285811a761244687808f0e6a2c346688391063a114c2288455160a2c1c57d82bf06be0bf41658716961b013487f4735a4de34946a183231a9234ec328865f0c1e0e2c2f98b0c8cb3114c22a84b9096e0d7661c90f919e90c0e39a8c512046324c32c835d19a10b2e39182a905960c0a1aec31d007634ec249837b1a4a023c154845308a2115462d8b05160e2bec15f835d06be0bf438b82cb8d0e1b1c02882cb170d316e1bd83891a4919666498659072e0c8462d465986420dec32c844f08a233341f98cc9162e108c58e4c9386f634246878cc7071e0c9c62dc44f08a22c1c5848415161d31461bd8451181a300460383f318a20e1c4fd4c51980230341bd8c0707e60c8432c8cc9089e11442128b168e6b34ec39a8c0d18020c841c28c5b0e96125401c8c570da61c7c15f8bf5076209146038c5117d5316e3658c57892a417a628c3f322f931269158be28e6b34ec1c283bd076a324c624808d0e6a34946878cd10556143c249803b063a0afc38b87210e96091c650810d0b1a0d9400686c7079601445c3c4b1213633d239acd3b070a0ef41da8c931892023439a8d09198e124c01d8327057e1c5c390874b18a211ac5c3824719352e1e1da8d0905560e142298455021a0d9400683cb19d243e4616805505d22e1a628c74b055602341238c9b021a16341b2800d0d8e0f2c02884b1213633a239ac50f18a233341f9873498a30c84249803b02620afa624cc5118ae316c62f849300760fcc94987170e9645f41238c4899270ed41de838503ee329c66e8ccd198e33441f985050e6b0c1439a875122fa091c6494cdd865234ec2479200994f34ec68c8d431a5e337418e83f3092600ec15f87170e9645f41238ca6a53b114422a908a8f571eac3be529b8d121d2c1b2836308d20be416642d180ba12fc168468d8ea21a3294cc733167d4a5e328865f0c1e25ea347c68f0e394a562559114a5270c7415f5291876649ba947c45308a21154188830f004212041c1528d877210f218bc45108aa029429083168e2b1c7438a4d3b9a764a2e2278451087d49fe2278451250e0be493f5287889e115494352898f0216ba943c98107c6260a93dc22524f534ee69d9285889e1144488528388a611445e05281864e0afa93fc99b07c6267293ec1bf0915267e20a841312f92446488927d133610ac4cf527d882e107c4d2517f819a)) (q (ReplayFast.packedGroup 6 0x4a5e33286570cc6193c94b52a38a320c4a950c097012a062a94fc04d07660b1a94ec429149d4a5e86a81cc930f0f8c4c35293a44e0f12841c2b321054a360108138a513405c8fb4ad5883e2b52943c44d24091e1e27d864f0cba1e1a940c64f0cba2f5a1bac3750b4549fe23d84810abd1d9e22681550c4e1d9a0a2c26d04d605140e45273a4be104c911527186da0f62937c4830abd49760ce81a104d5495e15a82f4a48f481431187b30c6d1d9e3b3877ea48b13042805235806641b492f4b458ab22d12756cead07123a4a916c371080d48ae0248138a4530acc15783d4a44f068415985a10915483627f8616846f08dc13652018c9e19742de827b0c2547ee16f82f4a3e3067c0ce8ce8a3db0db41ea51eb89160db482951d1801e07328c0c3db23020f52610c1550e8630828a0d14102c146f6010801b01bd46ae0a48270a34306dc0ec519182ee102a8c0c143070141d60db827903b11da633e90750ed145f60a381cca2e312dc3ab4d1f9a3e23628adc2c10b8f171c2575153806647aa807d00f1c22382418d8e0aa2a337746e883231ac945363d68dd2a2970c6c3d851138ca2069a887c03324be015c8364ba397462362885d25711b1441e0a4826e97332e643655105806600e46b35103806601046c250e7a46a1b3a86fc6dd1a411aa635480f0a19b12fc8e846eb9fd6390418e8fc888771bac21d50c9831e1ed2855c7670e15059e01c92510d46069a0b2c16502d2059a842c42b236a42140b3509f8212406a848c3a92315019e87c8067042d422600082baa1070dbc0155051a0a2269a82ac06b039134d60348d34a0a326841f2898a9c670be4719503f9d222d9475c50218c9e197430b501385d20f6a7f4c24b0c1d34de87e81ca8e570c6c3d741b3a04206ca36dc6db0e5641c269ac25f0395333619e9047199934be0c281009a3f432403a4d198aba0d5a684d1cf0705340e327865d0c1d33be19e9046816f1a9405b4ce981a6085a671c1770302040266ecfcd1fda0c747214ccd8abe42d41894cc9867a420a663c467245908ce2c18109046533068cb82ba8173002c05c4cbb821240da658c22309b91d4e01c8752955f00e45574ca7a3fa468264dd0bf23e1325e0c9914c98531244614429983260a6209fc03f027d2fde2498bf686bf00ec1af4b71891e2dc2649c4151fd130fe01e8c3e8dc7151c3714b8d89262e32628c67b229531260c9915098830e745ee4b6f89822dba5a5c99316952d060ca8b40986b00ec9494c338926442a616c4b9248930961489228984303348c0415582aa456a60fc19522a530062508c0093a301044e84c1b8bbe47ea60bc18f22e11f0e15287c28f830a943e047698cfa1da2603c3b52419300602082ba97f7031c0c987b5225603c25fac4a1074a48025f5c08d17c7141c0f34bdd893a0af25ecc3fb06292eae2f391aa974f130426186669743026404a903c8e8b11643a28338972b19e429790df23692e1e010801301fa03025b7c5110946122a14cc21f053242243df4b6587460ea475847fd84f609fc0e347fb8ff61ff42454b57831e064c42a4b558bd62f125a5d01313452d162aa848a9683088c06291bd22251f1e33e87c6967b031c2a283389667171430a4b1b831e45ca586c27513452c163a58364933f0f2c90b499782be265a4cec10b243d265e01e9051034d1e9600082bc8cbf04242c1903f079919663cf8651a13e1eb2222c495172910ee36681a688271cac36943f3895a401a1bdc03d034d0c0e021809920d10bf635a82bf8216300a09fc393252504c625b84b9057e04fc582813106060bf2098c4b7097204fc58285f30cbe134c328860f057e0dec098898d07720fca1bdc4b7097204fc58285f30cbe134c328860f057e0dec1f983ab13190fce228899d089e268c4cf865886f712dc25c813f160a17cc15f846108d216d43d286b5167a042c16543038be611842349272859700f4097413f849604fa15fc4b709720e141658b0506f60afc59e838905f90b2e25b84b909a60e2c1cc83a1167a196421d8130857f0e1425b84b909a60dec59e838d070e0afc32c9237161904fe25b84b909a604fc15f8b0d05962cf4181838707120e2c32c82fd246e2c12181c4b9096e0b2c59e8b1b09a604fc09882bf161a17f432f86510c2e1184234844f08a22fdc17e929d088a0c0c5828b330f421e9c3a586d5034e00141b383f3251a1962181c3bd13190b2e269813f026212e425b8b1b0bfa11842348303252249bc58282fd070a49ca09fc4b9096e2c6c2fe865f09a6194430b845308a21154402813f0216042459e9091192e43e460f413f896e12e458d865f09a6194430b85fd089e268c229899707be11444ce846108d2115487382fd027e49fc20984450cb2422c1658b0d160a00dc8819246967b114c22a8c3321f233ba599c46108d230a258dc45308aa32c487c8c2096231b2c82a4b0d88a611545d54b07839e435a4c8c2010f591c6634f872c8a1301548f64303876a49ba098c2bf1a762e9c38c8c17060612542848bf5008204c42288b6f161a3002284c45116de30042299195246e0ec46068c0707e60b845fd83cb13210c0e15f8ba70e32305c69d830317ea010460d8b0708a22dbc60084950a122c3615d82bd06320e148c88c0c8a1311445b78c01055212542848717161a1b1a181c2bf174e) (ReplayFast.packedGroup 6 0xea473146e58a3a0c3a106cd99063e36520b7c6570c9615f20b5c64b0caa183a0b4c67b0a8e05a4106816b02de47020b4c6e5210e1c0c384828702d244b2373c7470dcd04ce33d9149053504b609980050259347e25184790a2642642804c3d80aa30f40d1479b80ae15942478d1e8cf319e40c8879aa61705bc19b49ad935a26f411089b2a613042c0848f58a24b44946fe53078956150257bc6790cde2bda982c3a921894afe7908dfd063a3cda5cec03117390d7e249835e95d319d457452718bbe49c28f6c673257d08de2f08236a2af177c8f651078a96455a620c035188141562f391069a57133c82a4cc98a32332260dc14318350c16226830484170a4410543419a560d02981cf151e160ca46f85301a2f22f1297fcf171e164bc61ce90c4a5af17dc2fe8f4ca1eb0e845574fc1a5ae0e741cf8e689d5f3f0487a839f07123aba5a4d2f116914bf67a28f491e06197c73152fb82fe102a97cc0a3080a056a97bd2f71cd20e8c72d52f7874e0e9479252f5831e0a82979c0d30201132e26581c6a5e3262c977c3df1329018628780610f59446e33c911b0ad94b469688a44a5db249c48c92eb8442244a3cec92907c62482150c79d05414ba609b804e9dcf14142838ee6a23b44b43cec79d2239228604988a09fdf0e341cd8fee9d530e841cc838b1d514b9e5108a4104422982972ce791d0e0e4473f52e3893e3d3a970c4951ff94b7e24a849b09423f2296ec49f09423c9296dd2db07520e4c7cd52db9f220e547c452d98b0616da96bcf250742396a96ac049075e2e9a969c5810b6d4b3e11e92cea5a329ac1108a22a59f09c414052cd89364192965cff51f9a0e2c7df4ff587120e747fa52c980ae015476046a38d46068a962c03d1ae52c3624d81a69217242c586470f8cf61c3c89752a5829e493a47dc8fb121d4026804896a961b4adc4b34947961a251a944d2c510090a8633d82a0a4fb0c748a0c4a124b540268048966a26709d44a1511d8cf615b2804c3e512c13ece25c875693271e7489649879326261c4c44eeb84f249740a49107046e49f2717c39d17ed34ae15782ad05e932e60f580bd03f9242e95b818f12152bce09083c482ab106c0aa4af18c46053c8a086389553063c4874aa5836e09e404381d69547084c0eb4aa1a37210fa264c15709912a0e9528a7a91630dc422148258a320cf418747ed9552089445847e5a2d61c143bc91b48e8b06543a247c59c5e3ecc3e2832b064e3eda0aac67102aa44cc8fb4745816610a488e45518166450a035ccb9069e01aa2a4c05d036901ae0358aa51972209403585610cea4adc5798549043e23fc4a787ed22dd152647c87e5125e10ac2a4845880d701ac43588251972154403585430cba4adc42a885910e2218c21580cd07c60f94433886515e21d1416491c8939f31940fe4825997215840358aa31a56273c55091b51dd6087c412854915053bae41e8549158134ae035886e997301ac45c4c218a5e47da5a3d28922d529de0bc845e913729dc44d4af3927e087c4b64af190e22164431886110d2217420d8c2095df1744902870909812ba633b8af295472a8c4764ae38086030256acad515b92ace219841d085e2d1a54ecd2b153a2b8a554c8b1043e2aa254ec21f15392aae21988c69147228c45d4aa785d22eaa451c8df0442228a53dc5110a8123168e38458915722ac4624a7794ee089453d49cf93be087c4e746a98d521162550caab043e2be243ac22110e92a6616b8baa94ef29dc5594a9184462712458caf704462a4a456cee71dc60c6c775489b915a226c4584a8d997221ba53bc22314ed1d16337874495171f7411087d494f7087c53d489b8442226a473ca99043e2b62455c8ab044223ca45ec2010cb1229647388bd1149229e54588a691cf239c111821f15d12a2e54882251519239e54582251541229e45388ea917b22f411088e6954b259c10f893895472a9410f8af095232bbc10f8aa2917f22fc5488af5043e2a9a548d009152122fe96488f0917322fc45c885f04422162546c223151922fe4b4886d043e24ea453c8a7044222fa964d00911854b1e00a80230181309e0078c2691f723fc13a88fa9283253c13a8940a58b1fbc13a87e895e719ac579406b810e01aa954c319064e38c293fc4a90a8149be33d829c898319dc14e406b80d615c42604ba7822e04e2260c06b0a220d2c260855e8cc7269c96289a080d70d4c1a8927906964a94937927f0cca195c331864f0cba2e9c0ed819d21aa122c28d81fd017e02f48ec901f00d52e9e1a5926f0cca195c331864f0cba2e9c17392a90abe0f6c05f80bd090a407a93cd27925664ab4962c3e3132949e695992ad07c649e2961c31d1d251326264840ea58314bc87052bf8cea19dc57752bd829e253a264c40d06e6110a035c06b033a132415786650cc619741a5855f21f2146c1ec81fd01ee03f48e7878ca57712dc5b852b980ae41924a4c94904ea25a2836c03320da068a95bc197032223fa697c1791a5d4ace95989a6a54b11bc95252b5803a006400781bd203a01b2959c96b044224f2958c22115054abe1108932a55b26844b382211271476691491d8a527165c94952ab833e07f2954c6650cae198c3278ba7254f157c28d81fc86830d0426482f48983130426581daa10b064484252a588e2157a937c47d24dd)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc01547f58fea1fc40154a29821a4cb250fc4950349285e23b92aa93c7128424a8f8c910b0e241ce8e388f87128c36f85408f3725c44bd83e112e51b7e23c84710a0111de24284770a8114d624184750a81142e829901889b72eac695905488ab0a5434185530ccd0d6e27d867f04fa185a144d0ef0af901661ad81af0492016466c849b05120d6c0d786c3191e31342838c7108aa01c46558255034a1b2c12786dd0dde337c0f3800b206d0d6e14480590c310a2663881f517720a240758b7b06b60a546328cc300b23364191850500e2444418286cb0aca1b5c66a90cd0f850d6e14a8c651986016466c81f517720c8c2828c710512088c182c49b0a6a4442144c1f517720a546328cc300b2336405bd111007202dc36940ed83ae0bcc0ec405998e201c40fb8c4d08aa01645bd805503f62ee45b3937880b331c402c81f708aa31340fd8bb90f3600e466187ad00b71b7436581a280b301c40d68cd500b207640fd8bb9175231c40fb8455189a315c12586cb0da2337c36e878103ce11ac124921d17e1016602c81fb17710166638807119aa07dc22a8c4d00b2330c3d686df0dba409436590350ef501665d48c7100e2335425c8b6105120a4c14a82f71932313422a8a19142e286c1ad80390ef64de436586d30d9a017402d80590dba1a943458cbd03ce142c07680e1016a0cec0c7814f060a287a076ca1b110a4bdc07684db145209d433b8aee8f37326401c8ba900e231c43cd805d0f870bac65e479b989a01c49ba845580e2080462644519d5a0e7c1c68fbe86bb064c435431793c62c3c2158b0882cf03ac3cd4131862e34ec098816719a2113c22a82ef06ae2e44070835d24690c5e0b38316826304c424d84951a8615dc69d41318ac2059c668813105da34ea098c16719a204c426e87830f161a2436a81a724be000401e8b91181a0b949488cf51a4a0f2c169416782ce12845e487c324b6114422a908b1a1e15dc18d8d428f872f242b087c31722128469d813118b2497a5e4c7c317220d742508041089e115483783568f871284020816705e634ec09881a70d9a1a2c26e8561089e115407d835682cf059c5c887c305de33423e1cbc9007212840d386d30e3e30e461a87c31a1d30e61c2839d18b635223e1c7c324da350a0b3c1671a92127c5e4835d0072069c369869d00ea03ac64141679792320c0758c3919ea443c69d81671a1e49f418bc2ed19a1059e1ae845108aa0c5c6508c5f02ce126c9358d4298730d7401c845308aa43e461c909b1a1e0c5c62f820126f1426e170927d19a10d76229845500aa015c1ae4ca18072114422a926d061e4a3c1888d4308f2349404580190652426c1558ca119a233d439682ed1a764a0e1e5922299430034941810d181a091c65052838216042465092831a494df6255923aa6f7012c0605379811a4dd29bbc15702454dd69ba846308c206ce0d981e6a6eb069c5cc86cb08ce4dce36e81e6981312546044b999732069a9b8c5db07a94dbe2e085bb09154db614a855b0ccd4dae122905aa6bf05649af533d80864cf29b4c629268a10328d2d1a50c6d42c68fa803d021242c29b3cd2d0726336a9b2c4a50b914d1615884a926894d8e2c985950b22061c1ec5361874230429afc15700554d761ce83990716333c1fd8cca861b0dac8ab91c907ae19542f1817f203e122c186840ea2cb459414e518fa31e0a729adc39d19ad4d660c0840e8c5318a4315848aa6af33c41674391893a0e42051c0a306294a36008928ca6ab14bc66d53538b5a2ce29a8c04b013603022dac4690b69000e226844900054d3e1cc8ccea69b49245c0534b82fe0f6299bd249266e0c0299cd339267d4d2636a8762a68f0e845b653458a2a122a9a1c03b26621cbc15d5341889a1124049850f060d2d4e22684490896111c5a982d71669409e648823f19591dae99a876b08690c062258447204d000e39386890e661c5c180800305754cc6226844926611bee37d825ca1b30ebc86c50fb875e272a21ac449088e10d21c8c391057a43ec99fc449089616041b0533d813600aa21ac63308694cee2258447071a0fa499793398e961d6299bc75f0e514cd622684490a0a0bfa924c44d08964922999c75f07d14cc60478300a65f1124225810b06c51dae391876a82a7015c16740918dba02440f481530d0d4cb62c68230a65717f42715329805e01d2993c033018241be070906e983f10ac60f4769832e1da2992c2930bba199a8aac53d22a92eb60528baca017402c0e653238bc60f6a990c2b306de43da8d1c14f22d6468c8f95213893e484a8d8c14f236245aa98fceb31d260c64752531d81b2072a21dd04708760c4a2ccc59d0b32199a1eec5df0cce16741ee531b97da411c21dc0d52079089e21d8226a633086481e8065262f131c0e55315831a21822c9c5930b22199a989c5d90bae122a988c4ff04fe07828f3c19323cd4c3e27c9264a3cf479c07a530d86160d1203dc5db07b501e603d800100f1289697b8a25112a087c5234a9d9e920e5c79248a3953a228a099c54502654bde97b82250442221297bca1b04462222919c68108bd47068fe802b21ee018c10e514983264472895c193053d413e22682910a9648cc10740f3a3ce03ca094c03d034e413c0944239890e122411c802a81e3064c078912b053944b697b8f1f1e92) (ReplayFast.packedGroup 6 0x40ce8b5916d21912a865508442a05b12a475650258b86185280bc5990701287650e888a9eef288c10f8a449a97352c1948bca9eeb174c21f4f6f86520c7468a4f6d885606448704f678d02185a7b2c0390082385a7b1c3fd0c593c0628885130ccd287651e821f14393ab685f848b0a2e40f273ac3e5123d39362888517225138e610981fc9b4f1d249518da69b53489462b49cd90fe087c4e64da7a08e08626d2c39f218935be42b8919044a249a6a4c5950701350e3a490469a770894520479d8f3a2492692cf8907163e42687ce9507323a3a473c39f073a3aea464c8e7119133d615b84b9232d337e10085072066001c0f34cd99d220e847e54cd587f610fa668c5f31da5331e221843f19870fec1e24cbda39a110a655c4c9087d2abe2408aae994316fc61a4c9d855e0b6c8f54235846a416a1bcc2af05b6050c1ec8379091532662a9806a9907331c26e4be7820a0b2a10ec0d304392f960c8841708b115ae31a90a90ad52f6e2f391aa955f07b483b409181220ca477e849b01220ca455792751b452f3e247856526552c4602a8076955f0ca404882e905e63d547ad84b7155e1e863d0878a955f123c26e85651df9142e28590f8939746dc91147a18daa4442155c38d05551e4e1a486e9a08e07f2372c69d00f116be1d68c9887d70c541f58bce8a531474200831489df13bc98943eb975a445c1884367a6661ca219fc09f067e0c420b3c3cb1ea904f620086e4821f0e2c7af40e983961e4c032903c81230d9c0b3832305da0bbc0488e711ede369c8118f7301c717cc604409185de0bb41b3816707d639dc6b780910b5e39ca048c36700ae00bc0b3832b1cea2fa45f282a706b20fec5d68e4d011a141c8878c9d24c61a1c07480e30122488c09e810f0d890fae17782ed06ce0b24191832b204601341f58f7d1b563dec24b84d91eea0ecc08b82c708e614a21f5d02305da0d9c88a83b9091a11c423989cb07d632846558f810072015c1e5838b0b022c44344874b059e0d8419983f1061d0fae177836707d613646d885afa4c64a0a26cc3cb096e0a9c2f9838b0b021e8400482d30e521a2439287810f0611b437485ae87d736a460485f31ef10d9e0b3832306560fac24782ef05c236947378f651ec2445481183b908e63dac2f9925f0da21b343c0868b09c614bc816838b13963d8a0b3c16706ce0fae17682e11ecd0d9e195836702ce13641c28037091e0b841f58bda89b313641d58c8289b30b847b1416786ce0e1401b84d907562abc65e8be705de059c6d44be782161e862c084b7092e0f2c2f983650e9a1d2c34587a117cd32f665082ab05da32ae1778dac99430bb47bb4aaf86ce13641d583b7070a3de4155875585de36c226cc367065613647be83b1155e32847ba44d986562abc1b3838500ae125c26c416782ce3c02155c10b055600dc3aa4ca182160aac1c2803705c22f6c3aac05707961d5423482d30e5a1adc34f800d025602ac0394bdb9eca0edc7b54755821600dc02b83cb06ca2f6c3aa4aaf85de36aa26cc79f20ca1b4c05986b502591116059812c87d717cc606436786460cac1b38013020600841638471095a0fac87a8f7317b23df21f5c36707d6040c01b8aaf071a11121b3ccab06ce0fac17684d91eee042c5574bdb8d6e1a7c09580b300e50d9e5ed836707d60c8c8688c8f079232825edc36707d60cac65e8f7521a20f245ed4cbd97b60f2c641c2e11ec914a686883c91906323c2944cab86ce0fac01b832306560e3422290d107922f6c6478ca185da0b847b78c83a4e63d825edc2ed05c23dec294d2731ec9111617682e11eee11147b1436787d60c8c195848108e60b1c008836707420e341708bdb05da0c542948f7b07f63dda5edcf6d0b2a3dca294c48106260c5419985290b2a0fec7be45299ec6498c5bb436788e60b1c00884810afe0fac191832b0a520bb41708f7b1ede3d9c5ec8313062a015c7bb833307e2042c1e5935706cd14a61f584d9891e00dc92f86d322a61ad434e80b300ee002409543eb86460cac64182ef1b56369c17682e11b5a369425b8bdb095a2f240088013193236a408583cb07d615fc240836506261d34199872505990fae2e485eb22221b3434586d30ec21b2c25b82a709360c8c6d3832b1b56136429486c70afe323c1f58da897b7126c6d891110be61b4436687810d162f6c2dc4c8385de36ac6d38c831792004c1c68da919331654647c3fb0701320e1d08db098eb06dc10e4c71913208945254c5f894615dc2a04c4d87f6301a61cc3b925192ea6229918286ab13f4884425993560d544d1896b04b2243c21591b50eea1aec86e8ba884b3243c4d58355134609640698c3920792fc62cd823a86ab0d544378c4d069e269a1aac355134e0964069903d03c625ec4ac89ab121e2fc48b5901716c12aa63368c7484b325ac4d58929121e2aa42a989a712f610cc297825912b1252e239854084b315744c18553134e19ec226854323ee1ecc3dc87bd0e0248143cb871323ca15a4937825909a609cc8d0894a98b7089488e4c4d844a25aa61cc1e30fca256261ac3c717b20f12606c581021648ba5f8c9ab0866243a0abc15706e610225e4c3b7177312b41634ba9963625625c8c39b073239a25bdc67102a2107c9274b67818e480a5b0c66d18412bbe2ee8616906b4b6c9724833906a)) (q (ReplayFast.packedGroup 6 0x240974f59808249548c44f558872117c0bc91b88db71b6c2a444e38b2a0ec486844e189c611842704eeb806201da2b3c5670bf2138a756c0ef00f1005e00b8eac9d1b005c8164289802e0a22739c017235113be00b84ee955f005c5574e6f802e4dba71bc01726d138d600b933c8c53005c314430d802e0c32719c01726bd38b600b91c09c47005c9894e19802e456270ac01722a934ee00b8eea9a4b005c95a4b45802e2d125b7c01716dd329e00b8ca699bb005c8f44c9b802e326a63ac017217d1e3600b878c98b7005c8304c3d802e43ba5f2c01720392f5e00b901e8103005c040402b802e00aa245c017091518d686491630c75009620d85450a5e19b431080250f7618d25cac59d07fa0e0a5a0c03d15ef160c9094aa98a960a6215cc03b05712a2e27c85db24c9201e2398806951319c48fb41678a8e059a426c04320d1115618e934288a7114c9b1435d8aa631d211dc11d0475065e0cb835c889f113c22a48378cfa2bda408c01703fe1f8c87b480788f64a4a402c4271729200e1d08fee80cf445c03348018fc6200410f82231075200654587e28fff3d740488e028f7f1c248438711052203140c987bf04b605d23fdc6712256305c3e647f9806630f23fbc4fd03b51fa61a7843e84d304ec134428581521fa212bc623032e0a3c223814f236a10ac3b987690e021a5412b82848feb031c8f347ef8fde204440b880d0a5e032e0c980ca8fdf02cc0c687ef0a8a031c5b38aa9107d1fbe426915f106d01860c680608fc71f8c3f5d1f1033a067c84b92c7142d16ae17c85aa8fd3149495547e78c4645a23f0c0a9255518f631e8389071a39e231ece7f073e3e2231dc63d0c7e18ea3e5c55d25451ea626381d321ad1d9e04d914e8dfb15c42bc85928d532e44731429b8ce249dc14d4675831e06343ea461f832210a405986a88b77110c204456f9bee3c6c1948f388a6b298469d888e890f19ec88f44838946150223ec0170b76170464d447589fe09fc04381e088db19fc88444518cfe2f5a1e0c6fd0d990e1e340920c86cb187c30e846c8567015c83642b1a022383a156cfc31c3a0c847da40c999ba38d47dc83231c4100a664c857c804b1d1c38382f9261644d200bc2ad0566032400b80290ff1005e00b8025207639ca157d0051d1e0e347dd40cb8a8a316a014c3bf049e0f02012c0cb002d007e1c38e8c802f20043f78029003e009400b88070fc20d3c1a888030f96457c3fa40cb8192032c73787a908a1032615782b10fde200c2088197214a1dd435d80c901521f8458d87ea85630d9440042af86ca0ac473782af100211461f18804855f032401282ad002e0abc27c906905e910f67858f0d06363c52158c0c9004a005c06083512452195415882b3055e0f5c0bf840f087d0fd68a08f0a86cb0324012801706a20302151cd25073a0e247cd40cb88ae121c23a848308fa1fa43fd40c98192032c400410f8ce2479a064c0c91682043c23a84830a822d0420882a306a61f8415782ad05ea01bc3e587ef0166064433e86a9018e03141b242a381922d042bb810e82cf19ec110856e821f0ab415782b302ce043c151832307ea38620b3c2af0566059c544831d1c6e0f2c71443f587963852151c2ad055e0ac415987e6821f0ca418d810e82cf0ab415782b31f7e0f2c7d640cb869e032a087c2af05620acc71183cb1c59032e1a883470f961fdc06587f9003e005c01480250fea200c15682b3100e14d4297813908a1032e00f8017005200943fa8803056210e43f088070a6a1ffc059852f1c6503265a08e6f01920abc914865d05620acc1eb8185068a05fc32a840f02ce0a3c2e5903b082220143ff87f7100619cc2a287670fd503261a7810f1cde1f8415792290cba0ac415983d7030a0d140bf8655081e059c147813b2076104421e838505460ab41588801100a1ffc3fb90770cea06440a882f917ca3d943b987650d2a0fd406480cb021a1a3490b4e7387ca20125a0c029003e009400b87f48d5b1ab43b84a89855e0ac41598fe307963f4a3f4c7f907be20023f3cfb107963e9a1b2c7f720de1f9a0f4c0b31681059e15782b315121fa20b0c18f02a2058209fc08f0a1e07a2087c13f021e059c1b28e6f890611f423a84870ff50d9609f810f0492090c862903b055e0acc54482ad25123d420b3c243218a0ab415782b302ce3d6209fc13f06c938168b691e486cb439408787f8827f043c1278245055a0acc739813f079643147018e6d00724c2415f86b10e960d94232921e827f0ab415782b11ec23d547378e050082128409f90af057d39ce15682b3218a3d62087c2b3021e0e241cf8f79049e09147394f79821e0e741c482ad05663abc1218f78821f0ab415991831d5e090c15682b3021e3d628c1c2ad0566093c1228e6d071a3d621b4c44b08920da28bac039011e45d28b9c49b0a0a477c0d3513980724de21adc5dd06b51cae24c872aa22b418c15e50f588861f122a4c4bf0a9142a613081caa13702a48b95077889a1fda3d4c2ad056617141df47438c463db235cce3f1bb603ac7a445aba2721d0c3d444bd816645ca030c14f0c460a343368545018e113421891732286469435c852d0e021d0436485ab22d644e459e84bd00c141be2ae82af056203741a2503b8bb648a281bc0dd20750a26237847b09ca0a2281ac43113cd) (ReplayFast.packedGroup 6 0xc74793516d91ee24ac48c8b7b1245458e237847b0b91456633f828923de15f4308854d053d2e565ca83c48987130c2f4515589fa078220bc4b9082d45262ed814aa27b47bc93249978212265a89ac49b25c544ae6f780911e0d449e4bd913312b9447e1738baaa1ef179413850f18a46122a877d0bf03ad43b61b783d6916322c421f50e5946e188c53750d599e23ad2860c269127142fe263880ca15f164c2cc83c4906320c433350a9847a092409146138cba193c30950998cc2061c1ed508f84960f1a843c13500551bce3799216a0ff195483f50819c46183a425c1d900c607649328661109541fe29185e48bb317640e650779c461142737c54d1cde4a0260fc019183d41be87e81cca0d716648685069835a09e4038880ca0cf05f40c48100a0c31fbc406504d83b60784820c279162940ee07e80f7031540b62f28666a03f340c7f1c295043240f40328fe2a03b01940e546b380321aca80bc29f1a05402e80c82f49fdf32ac0154a31936a1f945184fe38fde072a0a8c41d02a13f4e12481e08d67003c3594ba99752178c24543df87be2582268c2db09a13efe2d680c89f770bd41a490f89f6303ac03c4f619c22382c18f8e0e86eb18a41ba4f019002434273ad2c31d4938b66f38deb063637a268fcd1f074a0e9c7c84d1f9f160ea47d04d0987463a02678c39f07420e6c7e345e58bca17842454cc18c521f8e719840c8ab707fc3f1855b0aae39bc6814c258a3a199a304c5f304b1180e30186090ccd307e010814a97e3027406f4ba38ca619942be4b79899a42a258ec1ad00e2166c132881909152c5661182f4960b06b4038818b17ca2032359c01b1c591a6e34d86b30259279688b83569293052c0c54851896e214249ac34506ad24a602084a1174524865bc88d890a7073c89e485189263302427c2791845212e27d867f217a0d6c3f781cc908f499430a84a91c45210e719840a8d63042c15f83cb160a1ac2420c119029520fe4a489a690772f5c1eb48398ebe0f9a182c50506091f4e73787d2906718a420648318c521f5a417c2a700ba45d2416c4a3247520ae33f84fb221120a613e919a904f0c2431593590689208e2d684310c75207e03480650315206e2df8e8c86230c4c188851d08151bf624d81a4826304c437e481982623c0240bc131202d20560988bf0902704c49b643dd82620f72407c1312541166609885988b2704c42c9480d8262402a405c1311a3d202609893248b3704c42cd48018262473a02fc13100bd1fee09890808fdf04c486a47e1826242623efc13120991f7609890408ccf04c4333418b8262062a3edc14f0c4646923ecc18f231e43c23ebc1310b3234221efc96707be258a3eac91f12420f7c49247d39c46184a1fcd1cb07f11f462fb90c08f9f17cc24883cb09b22c523e6d06720b91f2625f86c68f7f1b3434588d88a0311cc28047b180661d5a284c0330a1104c6942928b02611e5619491408ee30e24862476590d6219c1f1886e898b131416f474187961ce467892168e730f2c83846958072484a2ebc49f25b1105e01e8756882b423c4b943f987f227b420a89e487f3105c2158b1c866f0384887432f8bb2175c32e8e1523f105460a882f9065e1ce43a08765066e190c1fc45598cba193c2ac85550d1f0a7c30945c384964daa2dec4270ed10a7e2e185bd091509a649a83e5127907764928e751251065624e83a3064a18cc34787b0803b00743ef801d107e205c0ee819510a5077614f8846803b007440081958692077200ec1dd06920d1c3b8801d032a09a442741958fc619bc0ca842708b21ddc3cb84850d290076013801d004600544218841101e307c41947738ce231223b8c7e30fae1dc43ee85470cda14bc2b687950f221f4c5b084330f991dc63eb81dd069a1f6c21391230fa91a5641188148ceb0cac79144bd884e448a242c66d0a5e46ca14fc67b0fc602cc62442858c42107c14d42698fc6151c428852f229220e212dc41f1ec1095e0c68433097907a621481e8841f0dac1eb41dd8fc6095c3e687e303ba15842a382690fb21f4c3ef866d1002053c3f180cd089a06840ce86750faa0a7c3888709184a421c902813b041e172c12d82710fa109a63f1825783ba088c013801d004600543f7883303ba1f8c11180c50a8e4524142920283bb206c0ee8257105e202c41587e3043e448c214882c84af1f4c0eec81b04ae07743e687db0faa448c21587de83bb07740ca87e3018a095c13491270d2a1c4435580f500de1214404426984d2203234ac7e30cfa1f8462441dd9036214440d881904ae21244098839029e1f8c2a5844d0ff6077433887090f7e481212bc81b0fc6095c10f880d10721f8c12b821f04d31f248b7883e84af206c3f187d90fb6113406687cf0fbe1f543e6814f03221f8c14881a1033a46d412b87730fa209e4134869483bb1f8c41c867122561c443558771033a209c037881f09fa09e40ee48238856448c41d481b869e2066425880110a620544188623029e20ec3ee8815031a1f8c2a5844d052206840ce86710ff61c443848c250d9204ec2e587bf04e220a2242c485033a317c0ed48098fc603144118809103241ac059881a930f261c5a5898c9f3713d4275848a9ef302cc83f4f6581b600aa7b0c15121da42ac86446e1832a1b82097c49f185248440d240018002))) (q (q (ReplayFast.packedGroup 6 0x40fc5b283a51ff115d6321916881f320642a04083a1322ea2031c2932059008e07c891b0aea008c031808305e62ccc6b78351069607f482390f48107018c011891b05e603e459984590ade15d40fe9047068e110c0418925235224ac2978f46810726848e2912312d1018e01180f91236018c1a8834b03fa411c3e2900f088610fc3db91990f39018e6b38023123611642b7806306961ba2031d0c3003a008c48d82e901f24c0c3db8bab08b215bc17981fd208e148463283471b4e261c87481c322b61a3a011c0f90aea2a9c01182f300c640942a08e4d25d9018e553835105d2496c55381f706a2020c7f782e9221a45940314fef954e008c2ba891b06a24b444d684291eaf1da448c44dfa5d6249a011caa70a4a03e448d857509be1454179835106962fb40118c95129615049a2890b204a49dc4938925245a446c891854515bd137e17982e909bd2a9e5538d678aea35ba61ad0c51f1a17cc7c84aa78aea246c07c82f305d2137c28a801d192a252c2a09345204a49dc5538a7089bf3a3495f85fd092a0694366868b09be12dc8ba8f18954f29d44df889722be292241bd181130d1a56209907088b330d48c28dfe81f3092407c84590aea246c55382f305d217ac125823d03fa35bc07083510696411c3e280c908860e1486286951bce2bdc7ab465fa312379c0d144598aea246c07c824b0a4a2a9c13d8273192a435c1798d030cbe0d4410e92d1106e242c4d684290ed211643ba87911acd38a6719840d014e3fba32fc5750cbe289261ac31b1c512a9e12480f9049617ac7e0823d2449197e6818c9503ee435c10c40f985d20a045d580f906a21e7207cc5751ade30d41408253123603e411e81fd05e60d2c1258249208e197a07ccc3501f20a0207fc135130d03e604182930aea092c12481f7142e0d4407c8aa7130e0f1c4a48cc7236e03fa61ad0c30502094c48d91fd047a07f417982e9049609245d5865f208e14841a38c35130d197e32f8f3aa3fb47f4861891b0aea092c11e82491f821f0c1a38bed257e3cec2f99225a18a4892714c3231be537ae0f6925496834bbc4d0469596821a5401c803d1bd51a563ab917108d23f8434a8e2896833adc7fe8b411efd3d5e70180b71ead379e01c803d1bcd4a161d08b409633462c91249e9963227a2940c65d0cae168c5a2450188f614021c9cf0b1cb20e4c7874ec3a06e0d5a54ecec3153949f68a08d0e9d870e741cc8f1e9c8b39141c68ec28d532e4435483a11e9149de96b8f130be63c5a939d1411e4949b64df8a6d14ea1f9451d4f958b92490c7ca525d9c9a1502904c26304a1481e8dd8ca6874f3f2c1d38fc2843745047904063a412018c90380d3043549560e1848a929712044a551b3878e0f1421c838296332c9456c825b1631420669584cf00cd412e1c291b28aeb0d24825904705de0bcc84084250aea4954807834f05d2496e8b287b6a4ab42041798425069e47f617491650501197e93492bf0cbe44aa212c353003a10922bad04b03c60d3c2ba508183ee412a79dcf251e760c74700504b83fa412c33f835305e6007429e853f108e092c84051a3892a089a8c1d0c50559412e82582f3069e0ba40fe85710f3a0d4c00e853d0a7e460c0ee504b869e0ba4904806322ca086c0c2904b0f393a367868df1063a3c2a4f6c9ed130d11f63f5847c802f1fac00b4e738fd63a32737c54f1cdd34ee8fe8e72955f11c45574c9b8866468a2f3c5e71a75201e2408806904f1fac64d45558aaa209a927c3fb075611c418a802108e60e02917c08500fe021c00e802a8fdf06b43f7456b8cda15aa606c3951819136624884d88cf310a433c480b8a22202a8f5ce591e164c1478b49fd884647ac4fe522d8852109c4e050c38022430a86ac39721a948a61ce8eb49a1f33c46874f7586a600747ba50d5873a43528e0d1c1148148967928efd1682396a8e0c88f043e288211dc23b04a115d62ba8a508b2f165c8e0521f95ba10ac4eb5217881e10341d5844283e711e40f9516597561e72872d0e522c9386692e8e18a107103c1d588329f2b177c1ea494d84ea2532650d0c51f15251e4a3896694cb47ac508842d13f928c618d8f9485bb1e740ee91d907b20b74841468f9942122a08ec11d031515d65188a5689df32241948bae89cb13942ba853d09de1a3a1fcc3f914c9484633f8610a41b14f442352039b660ca46df51f186463e528f5c42f08662d328f4c18f22c925564d2896712aa188c8b2c67122c9479e21f83af23cb18a42d151df8986199a878cbd707b13dd661e90f09acf25b44a7866f23ed35864a48f75078d2e565ca8d610636359a5cac329063a374a1bcc02706f1108e22b91c5084527b65ca83c68a9b110c1fe83c4884b19fc2a64423862e108c21289eca39f109c21489e08a9b15342be51cd882248b41fc51cb8456479207fc0ff01f2062a5d4cba90ccd0a2633f8288a383165409147cd86361f32265c5530995405e40f81c88a9b15342a790168fdf01c43f75173855245ca8dbc17f014e2f928cbc427232d46ce1bf8eaea09f093c0d740a39c66028a066c0cd209d46ae3ee813892930f1c1e283ff087d017e02f8948a35346944da842113714696212929c94cb299420e89ba946b188c51a5197886626ea8c7c3dd2646122a876c14321d9460e8ab848b09a3178c26851759bea) (ReplayFast.packedGroup 6 0x2b4e0158ca71022029c32e934a82b3013c569802b10220e040ac80a695e707ec124804f03ee445c4a58c9504be1494139923b14f6005c6538181030a42a4569c35908ae0b441e4836f06ee110452b886113d249f41128ad294af295c369876115e6238c1f387c7230643142f9841b1f8d2bce20c8af31a1d43061a8914ea03f1a0413d816b203d03e622d80f8a16b411c85a5041a22e2eb481b4ab7909e0bd2457cab1115e089455b43dd835a01c423d917d07b9097e0fb825e9687252c64a84a9268a29ec1a2425f83f6097a427c84f1a552ca68e7921e95c3431478f4a9da18a37ca46dc98510e225b406589a88f8f2ca446d8ae101962d0a1a0d00920a20884860425f953a097c139824b04fe340c3e3827f06811f1e10c92ed0f8d2a7612f82490a4a09cc6758a898886242c804905124de1c2c3c890d5062e1da45a68a89159d097e124825f03b611dc820804f03b606e412583c7078a10fc65e8cc70a9a2044714425f8a4a09cc124825f153a39d4485841112362464495900b8b7a439254ec281047a2f6c3ce425f84be0d0613d900a84bf092412583c5078e41ec342828104be098465e8aa106811f1e2218a9d0f8d156e2ad8fe5902240f25a8d1411e3d027e04f8bec93cb4bcc4f2413f9fca27445a890c5034e3ed47788e1d0d961b7409f4fe593a22d4486281a70d961b742f98ef51c4204fc7dc42d1868e0b424e4c9c91ec53a1e7b2834484e33a1c1384f6581ae3d927b1cb57054127fe55483d8910b22141c4839d063a3f9246fc59d1ec5233e0598864917722ec46f8133119d27664ff89d903260a825ebc0a717ad334664a923b234927be6688ece90f727fc4ec887b019627ba5a8c4a1093e12547e548e395ce2d4459780cb11c5295e4e89189034e12541564a0b948229844dc888f22be293a4e0cae716a204cc59749b5936a10c42178a56936b270421689b4883310b4217841914152ea63268ba8a37b414c4c351b79f8638ec18e8fe693fb43147e1431793fa0c5a5d4c6550cba2ea208fc11f25f1018605980609017202c2414aa98caa19743308ba8941f0c741948fea91db23b40598a0e952f2b5c54b88c715522c02856d0ad1b960cac6af481d86a615844dc881d111e297c531916f14654696314840ea197015425c90caa23f26cc0598888a06b108c81a8b209f173c5478587951be13e1e75f85491e3114e6282853881d30d3c0744e87830a4ba48db4d1f8652371a684cd1f1cf234247434e11a4063572707c30b014d28c60c291b69073447c2e3c5c7064e0ca47cf45c79c220c9470744e589ca3e1c1928a3089cb3e3c7cf83191f2d114e8a08f8a81d30d4c00e80e908a648341a9801d09c9114e0748353003a171c0ef82f50af215c43ce81dd0a7a14fc26890551c2a177c229836d24e20de41e283bf030e20548f345c78aee03a607484fd03bd0fae4cc89a507c626aa11ac97112ee0f944bd40e9a34a03a41a782f506923eec87e88391a564064267850b151616842a98235194e00440ee816f06a600748cc85c707d637ac7ba50cba19613728d2c34f01d247bc93291a50f3a41543db49ed878a0f444f651a581d247bc93281dd25be46928d6c8890ed2224a8d2c385218a36cc2848ec88f8f26e45208a5f234a1f1a7c3cf8b063e3e1a8d4c19b22db203c060511f9f1e3e2c1958e089bff176c03d9181030e37fa074c34f01d1289e8628f0a8ae723dc059916c8a63154c90341ef83de0302074c4f901d1148e524821f144d07be04d81ef0a4503a607487b7223e1e72074c1dd09ce0d4c00e84f105ce1e748ab848b0ae603a4176891b070a43147c78db31d921424298892a81d32eac0a381ed01d1463e2a98d3aa1cf439c0d3518581be1f721e0c2770782069a8bac4a7058d405e1e291b3237a1f5a28fc51f0c593c063f7901687a70f4c780513185ce24d288dd0c51b2120e641c8fba93db0f141e383cf154103a626380e8868327b487e83410ccd443622c8bc482b700640ad881e931f263c4cc451b8a36122a843c035007e35c2802c39d073e3a1a7cdcf9b0a36147c3ef483985ea416c80c46798e3a17cc41c45b98fba48aa2d9c5b908ca16ca26dc137210d07162a38678828f136c0e28d2b038e051c99142af81920e845a4401fa00a0abc1cd801ea1ab435468750f5892a12e46724ff3a1ea3fcc1c68eb8a1eb0e2c1d08eaaa1af07b42f250c39032120a84cc96312d60f844b0507f893e3ff281fc5f3082d27262a385451391105620a8976a05b298c52084bd14bd40467e58fb51de219647484fef8d1e069a7a3c96307c625aa36fc3c70dbe0f1273ac5c5078d38b6149811d2359022632e907e8047008c07d8088823b046408e4dff8c52199a044c0230086309c0444aef8d022bba50cc6610ca61842158d0110562286418c8e0a969338b473a832306523a2a5a0cb4116913096240830e8fc32f642408c8e8dbf0ffc1c146759e7617cc95f4315984a0c522b7c56f1be619d478f456f8ade0c941938dfe8adf3d1c1948dfa88b311642b743a78a3214743f086de874b40fc1d283a69c9b3c2c1cf8e589987330c1e34c258a323092579c39f2451204e0238bc88ff7204c69a87fa822b04545794de7878e359e45883c496cb0a4c2ee881880470bbc0114aa7a262463a50cd0111c112686517822114311a3e0208de6874b)) (q (ReplayFast.packedGroup 6 0x1a4a3e3c4ab0a82145c88b85250c6a14d2335c2e1175504ce05184ab058e011c0ed800f049209cc13c8c95039a08f409942579722095a1cacf3d1cc60e547a4463591b624e421888228267465425585410a2e32544a58017030a060488b81ff26fa0b1c0168013003a149417087c7070220cc20888b704ae270443d8635169e2b940998b2c8c6b25c433588bb031a02cc6f78de31c02450c84e42579272236c12b86350c4647a456d8af511862b7c41e8060916f102c411c8db1272095c12c4635959a2b0456880cb116d095e2d688230c6a1eec4ae885f129e1afc12b493991fe215448180cb121924de44089df1426032c4fb47c7803a149466883d7088224dc354879b213227043e38b57238524de220879b081610644018ea91d6924d600e82e11d0e0d5a484d0291bf918363068f44919f06e4467482f8372329a3e5c3cb13951ade2f9860d0642232c56d8b2301962c0a306cd9918123caa2afc2e1126911c665381cc882f0bb405141979b3e17cc6cd410f822e20ea051c0a305e6043a0acc90311fa23fc0aa8908821f3254051815910a611c4087827300462a0c288927f192a150c04385251a0633341a3806b032e07ec8bc419792f2065c4ae415988e2043c05180870046073c2ae864f06ae117c0bd81f7042d043e238851124fe340c0518023039e11c42888c95199a07ec29280a30d6e11c42888c9524fe29ec24681f7021e0e14011808500fe073c0438249047a18341a3855f1156040c20b8159066b25e419a8860882f07fc3e58259120a49a420b88a48f9743144f790110be63ee4710882f1f5d183632b801d06ae10fc1a18e28821f008c04281cf0cba021c00e806f04e6092430683470abe07fc10b80d50f96030c8ec82730f36426449b88e30816043c4324937926e34843f68e8b07423ee23f6c6dd0dae1eb477690cd1d7918362a183570aba01ac3f6459d8b3a0f52238c24b0146008c12481cf010e07ec0fb821908e20e1445c88a5218a1832238c8b91f8211c2482d0c51e41238671991a491570214917889183d623823e5d0b50f9518367908f25207e396a0accfc124e6183458c85f302b1202e13f80228fdb41440cb90088ec7007467f8e34810f021c01146b785d2028a306d18b1cb5181642781da87cb1fb445540a381460d441f2413f875a490a051c24b014604fc27f860d1016016451286048c1b028c27f860c827f07ec05187c303a20074251848324762abc35b8249078e43544519179027e2d4235bc3e508b6028c1f287c303a200742418aaf12720d1c22e89050872092405183e50f860074251923b03a2120c5578a7b1296115c269852504e622e445390170792224454e926907d2265c3b180b30d6e04b24cbc85910da2154628885e920b228c238ca9d08e2241249cc24911723f02150ca25144229844dc888f1482151c0c682a0926f0e741cf8ea7063a37b247ac3e110cd0f960fd83e48deb24e437a893c8c17252c26190c28c0b229c1ce8c8a87cb028c1f2860520ce202a302c0a30c0a182c1f2824911ea3f04453880a91eb028c512860d852a202a302c3e50f86028a1f2c24b01460f9483388f50c1a181486148f581461494139824904f223d454443e5814613fc05181d1049209e400e84a3090648ec55788f507ca08d247ac4830a26128c91d894b0d0a0e146b084c3114e20621f2c44307ca45e245fd2792601065e0cb82a0914f431402c48999a863192448c96f10c2257493d897887cb229c45f83e511451a6e34d8076911b21cc4468899112a222c8a38890838f32544f281c691c3204410b48cf8426329a457c1b9005522968628ebe910b43146e347079c762fdc70d46f9a0da375a37ac3e3126d19d645f88a507c2228a12fc8851e760e2c78e40a38496028a09fca9d25ba08f48a08e5b132e3bf2051c25f06a207dc0fd825f0a4a028c12481db027e28947e08a9d068e0b4651282731236215c493911f0166272209fc2170432407c0c2865d259d028e55b825f014609240fb81fb0cea445c22b827305ea0b4480c83c90dea4664935813e8deb3f0429286939416270233ac0a31add11c6467897087ef2a540658a86827f3f041fb40a3956e07dc0fd825f04e6445c13f8249047a028c22b82d11f820f2454e813f078a0dac93583f7a5ba09741f386930ec5097633a92730be639940acd3051e4104fe09f8b1911c202cc500413f8a4a25c445d80b30cea27642a1931a814707dc0dc81fb04be09cc13f8249047a2bcc2468471009e445c0db81b9035a252c23b852505ea0b44164813f10c20fdc0ac82f717da4c6c0518825004219742a1865704ba323c93e897087ef0f141b5835913d20cd6112895c82b305647578970827f0b4417a804f222e06b403884770a4a0cd41c283c5078e0dac1ac83d12642104422e926b0316053412c813f11b619ac31191f70f761ef4383871307ee25945ab84c08b57189c06385aa866b0bd416482d1009e445c0db81b9035a252c23b852514ae0bdc5f6931b01462094010865d0a86195c12e8c8f066a102e4c58865044a258219ac33504b10f665ae8af9044a23d219ac8db085a16b471f92751bb50976757840b07b222bc4718411027609744708ae5044a2d3a12ec66b0ba2097437c86f50e8e1e4419a91f71591295e16883c9009e445c22b815915a6050c9bb844114ad) (ReplayFast.packedGroup 6 0x24ac48d8925097a2462091c1190aee1f0a08cc1191232246c495885711ee457c49341198246008c08c85a50a7a14fc292801d069e242c0988847056a24ac48d91970c7626d43dd87bd0f6e1cf438983310f6a447a291d1af10462c9a08cc01d0246238408c8125024614f429f81fb03ee15c41a7892b1236215c4da87b703ba23dc09b813501663f946f890851eed04660918251003a238429e853f03ee15e42b8834f1256246c8cb89b50f6e04648d6859f0b363f8c60e852318d526d600e89c08233094400e8c3b247a04644da43e387c6208a441c27111062a5c21988ee91073db444148cd8856220e21488cc8267408c09941238246092c0994123803a048c125893484e321f443c84271105048e1a78281024619ac3ce41c3a0a61e72091c0a3004607ec0fb801d049208f4125804f04e2154c88c8fe503020614091893503ee028c84b8553052a0a040e18e150af21662138c27104960924051918d069e435418b91c1205a2d42138c24b0146007449a824b04920f1c00e80a30a7e14f414085e5049608f4138847b069e22c2138c01d014614fc29e82810bca08f401181fb03ee38541a78a2119aa28041384a21849609241e24a15a3a20b1a509c1e103b201fc505c7ef039920662ee8818940f13b44b2c1bb03b100964b2895f12d200944b642d985da281a06dc0db05b22d0a2f3c5e7183607342a98470940f0bbc0f0413181d206b40388a0102623852500c4e713ef133c17a49ef89fa3eec0ed49e5843e1bd24edd163248646924ecd23d037e489a4e5c4d1130d27266b3844293831e740ee8c9d17551f2e3e58e00936b27fc3ce49978786261a3e5cd591bfa37d46fc85810f9505565338a4914ea296c52a81551475208e8d78a1508522d6a2dec3310c721cec3dc43e388522ca41f185bd140d1e660df85790ae20d2403181a10f32208a458c43f1162479249ac53f0a7a41da108c21117e1238629f853d09f2388c9084555875a10fc2aa82e905b2013c47044eb9c46185c27587d291e30b9c761483d907a0f5a46fc4ff0c291d8e94691850271114e15884528bc7309c3b142a18bc60a8223fc51311bd0a2623f828891871fac55748bb84f2008a45bc4110f89212e27d884a9167473421148af8c52420a454c19d16091ac61c686b08343068458e481b8fd6206a446c4a91c6d222e80981e111030b9c1ed406d85ce01b241ec17f030a2f5a411c5e5103328c41364811803a2dbc898480b947a293452980cb11151ff68628e088bc306dc82a414588f617840a247c7902231d481e41c1a376070432e8e188dc7088c459469b8c9a2aa228bc9b5062d09be137919b2342469c32a865d0a2e13dc03145ab83d622ba2b9c64d14ed0e5617a834705bd09ee1a3827b072a24da2b4ce251c7630246b144179f4217cc7ce43f9951a02cc47d439581661ada16dcac115ea2bac56f85ab11850b46339856884df466c0db81eb03ae09bc0428be485430b6c1ea427b910223c44548c51118509860c680b3218d095e56a89d6838f1a6c45b89e082af08945484133882e04cc02d880b04f609fc124801d014612ac29282731a064df464a81c70ffa07ec12b891b0d520a842f5801d05c218340ab83470d02117c0bb883304c210cc20e8a6882af0b0c49a815707f1095e4a58c9526fa12ac292891b200205ac68182e105a20b0c12b8347087215cc44642d1a416340c2f5801d058e110c15080130d0237fc8358e451f663fca130c88d137a26cc06589b684af32ac49a413380b609fc0998a24838f150464a894b155e4c7400b413384f609fc00e80a3095607ec0fb8a7b2632202c13d827f014612ac2a08c951296145c5578017203e05ec0e3406785de0bb40ed405b882e028c255854104ae0a040118249003a1494170806703f640041ca834700b62abc1688d591bea37f44838e0080b7149405182570502008c0338395068e0924129823d03f61adc1708133058612ac2a085170a06325453d937d05260e140d68261103203e433492fd00b61b8c21988da8dc7265c47c86e31219016e0ff903d18b6040c02d46b790c225e44ae80cb12dd016e800805a872b19ac25585410a2e14941398357222e0e52033c0a304ae0a0409984ab0a82145c2818c9514f64df40118249003a289481e91bb03f6019a34dc41d08662bb21cacbc50cc61d9437a85471ec6259c0f488fe84af0e5412b80a2872b09e40fd8823039e04cc1ca8c23068e028c1c282490a4a40049be8c95039a014411e883d11721f1c35b869b02be449461f8dee8d3724dc34d81968d6f378c7328e690d6e397a45bc41b13b520f600d81ad00e210e422e815a904709e409980a3072a0b0c2558c9514f64df40e6801b12690e56051839504af0bbc0ed405b84ae016c0f387ad011a37da3e3cf491e6a37ec35b8f44872b06e40dd81cf03f604cc124801d014612ac0fb894b0a8229ec9be80170a06019e0c28181070a0b0c653810321524c84033900103fe095c0d1924b0d961b740f387ad011a37a212bc1a324961b4c7298b7f1ad504ce09980a309560b1c023802d0026003c8ca82490a4a09cc1408c95129608f412b8a2503922f6c15090d1136a0e542218a250502094c0d183470d961b5c1688e451fe62dac6ac42578266028c124827304ad1a4e6388a7284af12ac2a08517222e07fc29287c704ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7fc88b8e7306ae030c0bd8681070e117c2e58411013e1adc07a80f900c23cdc7938b8d1e3503e615282a71f4d03d6154806111b618ec3dd87bd0d561c4c07c8f7901ea03fe5ab88fe81f321b442a912f10bd018607c840b00c208940c9829711b6255c2a8890c80c3236c4b488ff12be01844a740f990be0a5c43688db10c621742268545248d027e32f86cb0d9a1b74345809f0f5a079c0468e0a813f3b9477192191dd1019e08c8025003a14f427f8847023209fc012405b8232009402d80a311bd016e012801d12690096012824f00ce32544a58025048607dc08c805b01da027c16c812503f6149400e928d01f20d1c5f680ff04de045449c811f224e0fe421781650d7a1afc39d87bb06620e7431d88da823f18d497f411591c621ec08a9127151a20fc1fc8433031a457c33691431579045620592fe81ff48c40e6905b0f36434c45c825f153a3cec74685f704f503e69188357222e073406dd05b130d027e1c2811900ce009402d82d901da07ec0fb8525003a04dc1218135013e0d1c4a58c9501b603e428a84830d6e045408f8a9d24ee03fc1fc411f8232019c012805b05b207ec00e88b904de23ec546883f07f20894383843312d9045697f8c3519420f64219893681f30efc07c86b7070a45e486281150706416c546883f07f208940e38e1a822b007445c81b91fca195c3f140f985621ada06dc347070a046402d80ed035a01c416c812503f6149420883af08ba10e40ad80db0d6e0d1c935811905b203b40fd8525003a03e454e8f3b07f217dc07fc26f04f503e608c8525003a03e413788b881f311c447d8a8d107e0fe42a1822502ca0b6c35e85fd0f2e0b4206dc01d0ffa431401c8f911ea23e2457b810d186a1a445b7825308e1027e012819b00ce1a1409a8243026e046402d80ed035a01c416c81f7003a252c64a8357222e3d9404f83bf01b60cf408f880d1152416c18587d681b707dc1ab911703f6204445f8a9920dd027e00e83571eca046416c80ed03f607dc21f809f03c243f49178e331c1d027e4a5882d1021016e09980a2804b019c07f8ceb01fe12a408c806700b60b640fd81f70a4a00742df80db068e48ec07c82e705e6013c01285c3061a20f41b78359075a1f1c04f91271202218422989e904ae31441fb409f917245e2012c1fb0232019c02d82d901fe036c254923b068e0e142d285250d6e04548bc9269153a236c208843902b200940ae80b3013d0456292811900ce016c06d834703f60b6407f84a9247603e435b8c950b4a03b40d68071003a22e4137881b0c16060422d883305622a3441f8225004903e603380ff0952036c91d8a7b192a0d1c2df83850232016c07681ad00e20b640fd81f7003a078487e808505d203e42e1883d06de11c207cd23b192a149435b80f9120a2a7474685fd21ba24da07cc8b920ea17a407c9183056217f447d83f9218a0f642198e1a81b703fc254811900ce016c16c80ed03f607dc00e8c9506ae49fc06d923b222e15540e685c3117d03fe08c806700b60b640fd8525003a094407f8115068e252c11c82e705e6013c0a64239868e094400e81e1010a0ba40a6c14d209625c4432887b0166102c54e414d84a22eac91e8c3b004220ea08ac0ff0232019c02d80ed03ee252c64a8357222e06b4038819b130e2a6411d880c81ff019c02d8251023203b40d6807105b20f141e38807022a11fc91e826504c6222c8d986df0d0a066c1ab86670686062a02dc24b00b503568e78966813f21c43f3885c80cf046427e806703b20784042807f0a7a14fc0fb801d069e15c4174809f2232281c7f28181030a035470a85e701fe08e204fc11909fa019c0f0834f0336007429f81d9010a07dc29e81fb0f320ba42bc82d9069206b4038807f039a284c23d84cd0c5a38cc04f85c908861d8c1288c3b13b2008418885ba813f066c0388525070a47240a68bc5013e0ac44a388fb07f243142148e1a813f027c189802100bd053630d890b08221bd43b28261097a087c891894680cf092c08c82490a7a14fc0fb801d069e0d242bc857100ce0a5484b9119263606ec0c081851c2a16644ff91a5087e265a033c5710af20d3c08c827909fa14f429f801d04ba3854033812303b60ba44c380838d3616740414123942a41ba033c01d04ba38542b8857906920d3c12582490232149409180671bcd048e0cd890b04f209cc0d6884f039a0f74038881f0b3205341e184110dea2f143b284bd0c7e190c14c896d12ce188c091425d8ae215e41a4834f0496046412484fd03f6149412e89cb121609cc0d681cf0fde186c1f1831707320e6c4418ded1afa03ac5c843e3a0121da44aa425d82320d3c2b885790692092c124827309fa14f40fd81f70a4a00741c283e300ce076c26883c7078a01bc03f808508221fa4663847f1c52030c37a8bc50eca152c10f8769153a0974476454b921625b44b382610c4619bc30f89d287c711ec4858273035a213c3f784cd0c3618b48e48bc50dea1d9406284bd07c6208c4b38ae9043e0a6464b854b016627ca25ec261043e1da414c91690a962ce2130c96d21c2259a098c4470896113459841238ed21d144e941198232048c2bb84a303ee14942418a7b0262144c340834716ca3f8c512880b10ae24744958927018e032c2a2866d04c226ca098c1190aee128c91d88f1144a) (ReplayFast.packedGroup 6 0x1561858ec7099e01547af91890d961b5c86684bc899f0c2c76380551ebe3e0426784b923121b3434586cb0dae12842868cb10d5d01561858ec705da0bbc7c08db105c2125425c803300aa3dac3578b990446146a2a5c30b1d8e381c2a68f5f05de36c4075854a8a9b381c250848724ea36c22a5c05505da48d47c044cf890e36c2185cf090a7a3e0426785650615133e267830b9f06147c18544cf899e14f47c0854b1ed6146c3aa454b85c2133e18580e10a7a3e0424a8f5f0082462436986cf0d9a1c7c3c7868b24a623647b98f6b17ee0aec3ca83251c0e3df419d876721160fec757430b9e1214f47c0854b1ebe462436786ed0a9a15446d8910f246a3dac02884cf1a5640640ff8229019e15847c180250616028c82d45519e1214f47c0854b1ebe4624366868b092a0ba40438f6b004a23642b28f828a9b152c7af854d1b62073c7a9853d1f024624366868b05d2310c7b5454d8a963d7c8c486e50da5152e3aa853d1f02443c1708f6a8a7b14f470380390a961b4c0d1454b9e1214f470382f31b6203ac34e84bd00ae4ca229ec53d05e636c229ec2e71ed6015c0fd8f830936467a291c1d30045147e07080248a3712544904503892a1efc1bd44d1892a478a266c3fb175912f61738f6a890f021c012447f86760bd2238c49b21cd047e98f811f1d1e0c7c745443b9ce20c6c736442f83b2008a214c1112075106e24f85b1034d0f4e1e9818a87ef11741e3409d86a602721f8cf67204a388a1f1c80922910f76012857c80fb01f401143c385261eda1bfce05182d059e110899302cd081e7b7820717850de68c58f0a816b00e435180b4836712fc0d9434386a6215a188c1d500450b160e78022854320042d7428388720dac7aa845f0caa464211cc3530049084e4e38879043e275a105c3c708fe0f120f9d1012235071e40f8b78838b441c373917e832f0dac4884091849209fc13c809103a213dc27681c506a20bb41a98685142e028c0fe8899038e0f1c0cb89c90a35071e22187c50469071604881d101c207ec0e28261038e3f0488d86af1149071e04881c503a207d4674827f04f201ac1a883530d0a065c1a041c585da02420cbc3c7078a42bc21f83fd06d6477a0b2c41b156627ea0adc4ab0145024604881fb06a6028c0ad84ab19c6076c800835101c209e411e8c950a8207349be851300a2485c21f8911034641b43688dab1bae376c1418d7682b712ac1a9925c81ab3fc41558eb681230d4404840bf8cb23faa048c09104fe03f407b81db033a02fc0dc878d100204740fa80d52252197466485a3099231d48ad84af05c220da05fc1db109e024405f827f04f203f407b819d01c208f40b280510036056c0e2913520ca367c6b68d8d032e4a120e2c353068249e48ad830c82cb0674070878d039a040c40082a1078644d418881a520ca1b4c02b86b51e62406c72e40d58cae07d489440cf8aca08a2048c09103b607f410981ed25e606640dd827f2002338c0ce834b0876035417a80cf038e456c457823912220d0a06ac1ed037606e40ce82e105be013c257869b06f216aa067d2f3033209fc1a9868503b607f410981ed037606e46978ce3033a0bd4067915b0586122c2d585992151033e17a835301c2110c828898707b62a9c32a82c50fc624440b28565038902460ed823d04f2338c0fe81e318ca02440cc8101101a033c0f9409183b6213c13f81ad033a09cc048890b2002338c1a9834b05ea071c8ad82c304720d0c291891123da485c186861b02622f1433186f501aa082c2a385ef090d08e61618385087e0eac1f8830d0f960dfc5e241c788860d0c35483168123076c427827f04f24004697819d06a6038417a834124f20e148ad82c321c60c340e6843f1222014411c81c720da0f7457b809087bb15a40e28da902c90f662b28dd687870d4c93c43bf8b36147c333438799862eb21bfc37f064636547998e5f05563c9a1bfcf411e5e399c1558d9c8367080402e81b286df125c2478f4c868736647a28f49120e3caa188cd9f1b36364c6ce87cf1b2d0c2e1a591fa8123356c0488dae82332e5408c42db9e3e3f0c2b28fc4855b268451c4299a36e4aa4156427b86fe0942137d0ef03c109862509092838b37647ec910f1fed04ce09991231366286c52381c51479097e50783231f69097605181fc84af095c70e8e41064a38ea12bc2571f920c9c7fb425786560ca47e1423b8922266a11cc1c70be61be20e3cddb259a3fea0b2ce3b1fee02dc7f341339376288c522813314d505760d38b0d20fd05660b5840c8267151c387409d849204cc1a783c5078e252421f836b013a053627e84f90f3902760cd8cbd004a47bc5d18451029a22ec011922f013a017a0a6c9ef0f3904ce012814d069e0f1c1e281fd015206bc21f836b026647bc2288c2719fe0d3c0ac827913de052c02191a882b30d3c3ce413389ce13c4099414d99860d24823908b03f904ce4e4843f0a9a3dd208fc32506363a8208ccdcb1b860c8c6af41158942125479040f58be603d207cc02106de43c207ad0c51e49030e1a78986813f06dc3a44067829e2af2030c3110811016e88c901d0431009602d8025023209fc16c405b8232009427f806701460784174805b24fe12a40ec808500fe01bc281923b192a252c2d285eb03f607dc292801d1666093c1228819039a)) (q (ReplayFast.packedGroup 6 0x126c17782e11aca478c713407980ea00b424d825f06360fbc0248e91034e1b4c35a80791f96010c6e48cd719a60c7c0fa8f211de2196410183a1203604b45f381070bd20634267407984be0c6c24d83ef00ea00b40248e91008637240d383d30da61ad417c825f0636187c1f780750092010c009802d001e01e40088e911b92126c0d386d30d6a0f4c16584431d2237240d386d30d6a0b2c2f380af1a921a7422e83fd07fe01645c48fab07a20f3c0c586672176037c58882151d9d0f4e0048b5880f30fbc12f831b00ea010c37e86d30d3a038403c8dc885970e1416542f998063ef203ac25f06360fbc03a8fcb0c3e0be41818ef1012603ec2828ae307a63a441dd928c87a7149424d830301f62b8c04a80971e423bc402c803d034e1b2c36986dd0d6a079c0ff824b0976008c15f8fbd117216541d683d3261e32642f3857c85f3097c18d83ef00ea3f2c02c861f05f23a441dd85fe85f3126c12f831b07de372401981a70da61a7436580751f96187c299849b1b9200cc0d386d30d6a1b2c34486dd0596042c7de83ad05f21432299c6890dba097c18d83ef1b9201d47e5861f070a0e347de850d01c201e2286c5e700b214140608cff0116025c04c80af1a92110c77883c907fa11740f3916d03fe05241e890611f5641c476742f981c217a203ac25f06360fbc03a8e910c3e0be41d08e910f3e1b4c35a849b000237245ac8e9085f33a441d080fb1d22016417c85810b063ef47ad83031de248f479088bd1d9e098c8b684bb88ba066a17cc03d06063bc432c921322e607fc2588f21117a3b3c42985f71f1901d612f831b07de016430f842902720e141d78fbd0b0201d417486fd1f561b2c1e5929b00120be203ac505093601642148139075e3ef42c085a5055237240198f21034e1b2c36986dd0d8e1a7425881f51de2024c0f381ff04023b3c25d80e10aa2143403a44bb984e3f4c0e443ef8c3e48dc24d83ef05de377c17091e31fbd115e214922a87df0bbc30d849b0c3e097c28282e121661e7c367878f07de18d429943ef8f3e1b4c3b083a1093618fc6ea84bb0756110c22b83ee897718bc31883a10f3e1b4c35a8be70d961bbc01e85f70bda169c25d91728c7f0e84316c79f097f1b4c35a8001233d12ee6e78b97172618b425d84bf0c921bec65d46358c360e843cf86d30d6a1b443c0869d0a5e16cc2eb85f700023bac316cdad047a36f230dc2e10c3e186c31682ef1af118b624d861f0c363a6c025825f00ae18fc31a8385075618b4755463f8936008499346358c3e401c23790570936186c74d804b246e097c282863507922eac02b8033034e4c9c365808b0032026436e86891caa079c83881ff039a392231ac0570936097c8688eab1fe618b62c083cb05f21b2c850461b8096186a30fc25f063e0c6c7e182ef1bae097c18f831b1f86126c17091e31fad0be6344874b059e0be41b0461b8772182e00585ff885204e22f7d15707aa414c41d83d721da193432a8097013205e423d90608a7f0e2c969425f8a4a14fc718825f09360bbc6e892751e6d179e22d84428a7f14fc7da85e71b4a3a8a2f4c00120c9179e688804908521b6409c4429822610a467f453f8a7e0bbc6e8453f89360b848f18fd085fb1b4c01e82fc891312649294345806a2c420e3c661038d03e600980f8842312241a240d781ae4c32032c0650421056e29f815a88f71fac3e3434588f60d122efc19f1bd517661a880248b97450470445c98d02185c57785d88b8310ac2ddd1b50e861f943ba852503c61aec84d81fc8b63134c0f045ab8f5617fa2cec04922d915e60c6818f10bd15060ad854089eb170427a86148a97152c33d86711649152e56c866d15b9117e2a58ebb08be3a5460c8795228243146f6831b070a3abc86a8ea70abf49341fd8481067e0e045c388008a97117c74a84a1004a038404391531af9117e176845e8a3f2284350854a88bf117c1778d7c88bf39a475c851f1d76159422f451f8a3e0b848878e9e88bf146c1708e9e871f0cec62943758a2a0fec5ec882500420e0440b84730af248ea014c68300510d162ef837485bb416c0d09054832b4a041a2418993ba055c43b417d8cb62e0c464400b80164b54127817d00b232a4862400b82fa1b0c02c824f0082002c6458c6918fe160c0ca81fb1911002e0be8059049e01240058189070a0e8c1c78ba71a6106260be88a6801707d4038817d00b2462436586dd00821b0c1278d45193e317410081fb1a7e09242838cb303ce0954005869082fb05f42d5824f0092062405ec18705261984176920b0502307405e882105b906260be859d0cca06249a8855e82fb194c0be845f187243022d5c2ef05da4584038459d8cca194c2ce859f847215f22cec23906a6093c176805904c2462436586cf0dba1e3c3b383530ac201c42ce92531912453c04c899118c516760388d1518f2453c045809918aa08045f1459b849a31aa2ccc3530a8115c61cf83971cc515a617682e7010e038436c8db305663e122aac9e3218a36cc3578ec88aa302440f0454d83c21e722a5c03924a114f601c8fb2885b10b45b0450d800e01440f381ff0391133e8a291f286172ea41ea4129801204a202acf0900aa3e0c29e8f810aca0c2c76384b90936316402a86fd1f0512f624d87cd231101561858ec70a96015410081f91dc1) (ReplayFast.packedGroup 6 0x476005811c86e7002c1d3405f8016017a1aec00b217d0cd60058830865f002c81d42fd8016180a175c00b103d0b0e0058814853b002c40742978016164a14ac00b10190a4e005880084ab002c3ef423180161f7210ec00b0ccd062e005818a840f021c8744205a3720dac97d419f8016067c7cd41df98ea44a20c0c00b08ad03660088021045d0206008823080c3036403083530a96246c0ef890112f225744a1897d0516027c0db808112de33a412c844d0a8a078c4a8862322d61c0438187090efe43242e782730bc225ca06cc061120208744be895d06a6152c48d81df12a2036423a825881b30d4c4bc82530ba244cc06c870924dd036638081df22d6078c88b912912de150c9434061866a246c0ef87eb0aa60a542088061036e0d744619097113206040c29075001613a4279857b106617941df90f680c30d3c1499127052a104407f81df0aa6158448d87eb040a2ba41038911053a009427e83490e1244240b78701202a08d48ad82550302036414b806120f2136c1b98c3b045e0b0c04e42559236077c88c882703c6411c4598254852f060406c8061081a490c189837306d60ec423c922f20f90a561a782931236077c3f5895d178a08d401284fd036a442407c9015245e0784139876912ed0a4e48d81df04fb09fc00587eb065e13ec415867f0aa618442c989651c2908760c7895c8103246c0ef827d036e17743d19049066a034c3f5919b036e38b40f5821d01022a8a13ac5c50c25097627f825c809f0b0c027425d88fa1852102c2051195095656289e722d62c82118c021112108be4178d3a842710ac3b4420796522b5a102cb1f13d62b1c593884522dd077e4ae81df255e25e20efc95d06a624cc10f8860836b0d4c27e802523dd06c610a899e835f39941e7845e830f0e741cf845e83071b7436b8cde82fb47dc57887b3024a1c048e58250828b002c025916c80db0bcc03640ed931a251413a8960817b126c24a8f4a80e3154c68c4059820e3f22005c05900e206b405e800b05de0bb40ed907a8017002c02c8071035a061c3298661052a0bb407682e10c2e0f6c3ce8351069e289207fc57901fd02f60a2817d001601c40d68295017a076c04388b8817b05140058059052a2894011906706a2012c5dc80bc828b05f40ef400b828a31ac005824b1915002e0058bdf093e051463582930742060c642879f0da61b4417e86b50f0231f491f8c690212483c80d85eb16e60754140418380162f7c01e877b0da20bf43c08c7d079a48fc634400b8306002c6454183828a166a005c00b02fa32140d78bae82fb0bb402c4145828a32140be818304e648520c1c0710526060c48a8255048a31a20c1c145190a09cc02c8071035a0bc40eb417d84e6016403881ad05e2075c1e1414589a609cc90d807109a609cc0d681d9078501660a2817d030631ac0da805900760514038817d030631ac3bd86cd0d1630b20d7c0710be614f20c1c1b106a6028c0c181ae8363051426986650ca6060c0d783dd014506be0be805909de45020bec1830362021c14a81af18ca01640128207004a051426982950cca194c2be817c836305142698071035a0a54833820503b628920d7c1af04e606c20d7c1af0426312a0d7c0710402084c0d78bb505d244e402e8cae84270974102c14509a6077e33286530b3d06c60a284d300e206b421781af828a134c03881ad052a077c07490671449060e05484ca828b06c41178231052e0a540d780a9040a051411c817c828b06bc0548205052a05f414a81af0152081450e8561052a06bc05481fd18ca081400e8059030613cc27d821323160e140a289db088105160a284bd17fa0ea468d421380b20a5410991890942462c36783850f1e007c92182eb028a10c482e8d0a85d7462429b8144852f08bc0d780a9040a009402c8295139e081a118c22f036208c40d78059015213bc2bb82ea846308bc5ef80590a66462a117c1b1001608c45d78297191208e411782eb80b20c744168c78852f01640d8823100161e545d7423180160814121805905260a54124822f0462226c14b8329004a17b2118c22f0492090c005805904620a5c19482390bd90a5e038892d176508c603881ad049203a402c800b045e462436586d70a9208c41758bbc84630164194823905d633ea117d14100b108160439066836306c412781b100e206b412481d9196a28641e141b180e2016464291890da61ad436586ef181e17fc01d80a90362353c1d490911a9607dc6308201000244e20d8c071190a2d8c0d682930b4a09141258ca303b232d40848255045e06c411889af145628b4102858702be0a5c92345ff89962f2a0dac07109720164361904f035e01043bd800b0d962f4c5d986d704aa06d2244c78f091117b60388cb71949132e00581ae828b354c8488c128257067461e8553028a132a05cc0b9025517a61a9892686870d0c44a45e7864641722d3c09d06ad14ce1cf80588a1b124c67a44cf84724df225dc23901450fbe15387c8836b1a4400481b487a70f4c1768e6487a70bbc6b6849505c2478c72e43cf87a60f3c72d43d3895a117c2f982e105de39746048d6c879f0ad42d28fc121890be606f82e105de373c24d92751e590b2e1708e9a84bf493c1d582c70022004c3f04215893630ba096c2d508d2400a083c25f06360c8c03c8e1d01bf))) (q (q (ReplayFast.packedGroup 6 0x336c01d84bb19fa02340d4839d071e2f746a6871705e61a242cf4153811a06a417082ed05de33f46a680e3173500be0d4844d0896111c01782e105da0bbc0a9832d05fe17cc1f387590eba1a24391876d24922cfc22a839085ff11342258cf9172e015c167872d0e521c9c36a876f0e662cfc17f8455865610d2196c44d089611543948467065a33e2233c44b088e17cc92483e7267233b222ac44b088e1d443af933f07ce17cc69441538716054c6768b8b01c634a20a9c44d0732119c0a98455167e1ccc3ae4467889a2e045cb8b8f2492097c3939299170911561cc8497089a112c223815314f216b41f64153889a112c17f86cb0d12054c1c8cce704be33ca17fc2ff24be34e217fc25f24be344a017c1a9092e113422585ed05e60b9c17f8b7d197e015c167872d0daa00bc0d342ff8bda0b9c0d484970892111c01d839106520bfc22a871d0ede119c673839d0a3e10d41a38cf307f62c5a233c03b05fe1c6c3c787170d1206a424b845506520e442f682f3089a112c16685cb08ce2e147ff839d171e147c1a38cd48bdb06a424b844d0892112c22385ed19ae00ec1c884bb06520bfc22a8cf90e2e1c6c68986890f1e0b342338fff1a724d6c1fd851f068e2c5a2f6c1a90bda00ec1c745ed8352125c2f68b7d05d232fc92485f30d121e0c5af45ed8352497c226844b088e1b2c36986890e461d849248b3f197e33142f983e707420e2c1cc8bf3199617b466745ef85c20b9c66b45ed86764d7461290fa8b3f172c5cd451f889a11242258afd15fe0dac57d44bb872206a424e845500760234226844905ce14ac5ee851f0e3a3534689876f065210d419d84bb1a7114ae1ce81a88a3f06a401d80b489770fec57f4391835200ec1c8808d1a5a0bfc38b868908d633b4173838f1a5111ae92485cb07b734a41798b8a871f0e7405a432d859e015c5cb430f989e4d04662420f80c231ca097c7a5059d02d62258447071d02360fd808d016a145417084ab05de1134223802506960d44697884902621a6c1ed40b5811a06a40fd84ab05de11342248447004a0d2c17083511a5e338c4248b350262438c457807b16564d4c59b408d811a0cb4862408d841e167c25d832d061e14940d4816d0c82335c65684910bea01840fb8c4f0072147c097808d0d961b4423584690dba1e040f38e3d0a5616cc11180b5086605f2107c1fb065a083a2cfc32d03f6083c2cf45dd8d364722107c44d0892111c012808706960b9c1a88d2f02622cac1078b348b3f07ec25d8bb7035211342238bcd0bea00941a583510c2a2cda196c4bb061e06a40fd839d0b3e2eec1c2832d1959106e1c58cca865b018420885250c8a19040fb8c4f0072147c365872326823314196851506ea1cec62f8ccb0f72335c2c086390835167e0d4839d269d147e24f905e861f0c3c012441397ba0f4e8319248871f19e45ee430f83f606a40fb835301c22ec4622838f18f614541e980a318e631b42418c870bea2e3463b833b061e4d7486243d381c20bbc1708b7518ee443c1768c86871f113428f9341063a0c8439b8c7319021b5494a879f07a5042e997810b0d1906a60d48d55071e121c5cf438f882634740d48d550b3e34041c782e117aa33848a090c50ee20c9c1c28d3306ea351a2cfc5dd05e60bb41738b9f19c2340425091e2882717bc67084a10b3e354417982e7173e104c680459f8b3e2f540d48d550bda2e7c17481f91a02319c9248731268117b62ff85ed18cd17fe2cf8bd5035207e46aa45ef8b3e2f540d48d5505de07e41768b9f18ce35442f6c0330ef641649a0459f8b3e338417782e105da2e7c68085dd9aa2498c924459f8942115217fc499153d06a617f8bd50352167a17fc2ff1919172e226844b02a50bfe0d48ce10b961b2c39185d71a3a0bfc24d84131a020cec030908b064a351c1fd87711a65175e18d93348b970bfc0198b0c83530bfc019849b03520bb46a8844d0d122ddc1708d0085ff2e7c17f8bd50b96167e67083290b3d172e17f8bd505e235441708d010b73315c365868924910bfe17f82ef19c10bfe07d82ff0bc634722cfc06119190bfe22684490a0a0c6c17f87230e2e3002209c041089a112c02b81a708260b3a2cec5651251166e1a580248b2747bc5504587882a2a2c11a455f8c660e642eb455185da0b9c2a5cf8b0a96403c41c85511c1243143b8839d073e38347098c4d1bc9154690180eb0aa212843ca92b91f25152e2e5854b01d645042a8cf8f1f0a126c95c454ba28236ca295c5f50a561dea079c19301e50e564fb83948a6b4b9c29a81ff0a7913ee8e084fb1145152680382f48a7b09a429e835114bd14f652789b906a62984531852f0e8628ca29bc02b06ee210a1eccdd907b23662279c11d04a113be3e2806084d309a4277835108ea2a941a9905101da242c18b82350cf649bc388870b0ef21e448528b4d18422b3a134c47504d213ca299c66d23c113be2778ae508ea2902279c351153513be2f58351201113a64dc8a5f1482084c531441b8bea106a265c8031d52117a0aec77b02b912f60ed884f03c1002e005855e88fb002c2f74429801610a222bc00b0b390dd6005837487bb002c8d543cf80161542185c00b0615024600580908543002c15043c3801616e2137c00b04dd0efe005916c8753002c78043a78016430a18ac00b0629) (ReplayFast.packedGroup 6 0x11341c88afb161e15ac1a68b0a850702b41528439001a00fc22681290506345c194834715f50a9601f800d02160c741948d1705071764056410b815a1134224810a8253054c006839f17fd042e1a38afe815b112422380ad1412113459a803f069604a458b40ad815a111c4bb40ad807e02b4059800d06520d9c0a982b5005e112c2238369003a0e8c472802505ae0a0c60a8cfd07f60c249b3813d11ba353425285dc815b113422389f3015a0d2c43e40ad807e003422389e7065211344f9844b140a0d9c0a9803b056a0a9407080ad0506009416b83fb182a34b467e9367021604f402b8d4d05e62e6a1d1c44d088e27cc58080b311a50d9e1b3836986961134223898086cf0da4223802502da0d9c4f34369807e0034223832900c2279c1b4815f19010da6030815317c10d9e0a9803f182a057c6a04359801a00fc18e83271a190a0e006803f063a0ca40128d1682e71134224817306762bfc047c2830c9a023a0b9c3d50ae60f5a0b6c00d007e0ca41938d40825302cc474408f8c960812006c03f011e00340948bf3089a05b41a38351069e25bc226817313ea009466d852f13f105ce22680b311aa00949aa88d682db1134224844702da2cd44f9815f199e110c1b5933b199505b601785a50c8a05b40b98641088e0d2c16b8cbf06b2231c03089e702be333c2218b21070a18dc09686a686b30d242238359141a166c66d852f14210d661a4834b088e02cc475859b26aa23ba094c03f0896111c0948a0502620d2c58980b311c904a6226844b06a20d1c4f88afd01662342006c08f0019049e99d8cec80e709045f7400d801a0bb417082ef06b20bb4170803f00e6049c67c84950252467a093c5cb0e5a1a7c02b8eea81570e6c096407385da0b841778b970b722e02006c03f05da0b8401782ef06ce0edc8008359001a2e5c5c092490e5a110c36a85d922222e6a006c02f1792005400983b7095a4cec0068ced04be352427183ff13b6110c2ed824b1ecd0036153812d0b96015c093872d0d3e01cc055800c86cf0bb417082ef007e0d640af8b8f19e6134469c435996da2fe42688c10861f0b845fc408f807e023c17082e90bde2df4180c02f0896111c1268cad0bfa497c9a483ec811f00bc0479023197d023e0178301061e1294196872d0daa444466d808f0aee48ec662432d8b96167a187c30119ae492439686d5061d023e39387330e5a1b542268449011e0c1c231905e861f315c66b4301a04600ba0d4d2490b962e5a01fc03f174a054e127802e821b16340868368811b054c1a3851e807f00fc5dd82ef05da0b845b4803d179a2efc9248719171100fe1cf803f177602345b482e9177e0bcc5e6813d87a630ca05ac13d08b60872046c03f1776112c223812d177e0fa43af871d0f820b9c5e6403f85de0b845b4812d177d00be01f802f016a02341778b68811b00bc05a803f05da2f340d4808d17a2125c17085f3177e2d7c81885ca816b00fc0d482ed016a0c0417782e1268e4d842f983a118122fe2180c03f05da06a417782e106022e5c99b8b80860304b467c830103574d2492f412d8896111c1b385ca816b00fc17682ef016a06a4096835907160cb2096c2e1007d02d601f82ef05da02d434482e1025a4d345cb412d807e02d4344812d0766012c163848d05c20bb40d485cb19f2112c22392490be64284369876107ce0e6496a8cf2825b00fc17782ed08962e2c694922305c233b205ac03f05de0bb436580b51716497c69440b58d9600fc17782ed009606a41d982c705c212348508b9717024cdc1cc92d5171d00fe0d481ab007e4d3c295803fa18a0c3c0d5802f011a06a45dd8cdb199e0e8c662803f0d961d9c3cf8bf2807f00bc5dd81a9011a336c0d58ccf07463314187876717e600fc20987a6807f06a4344808d19b606ac66783a3198a18cc01f844d17e602d465f833b078e2cba05ac44d0896015c096403f861e06ac017808d035200fc5dd8cdb199e2df405a83a30bc63312209c6d50f3d0e8e18f876a816b00fc0d58610807f06a41ce83a3061e06ac04680b51a822e3c01f8c0b00820e443b38d0c807f06ac0d4803f05d233cc20982f31a7102d604681a908362e6c02080b505e6353220dc1a9093a0c9420d43a3835212740d5802f011a2f445e383250746106e21a876f0e3a0ada187c1ab08aa0c3c2d9808d083516ce017808716d1115622a860317e6184c0468cdb035206ac6678633092e16cc3d386d5011a336c85181a88b6716dc2d985830bee409a309c1ab0c0618469a781a88c0706a42ffcc410e4217b636a9188883703ec5ba841b00c1115609281ab089a111c86a83c706a20d2c595441b971e0c945cd430f805e2eec07d8b7c835706a422a81ab17e60e8422584470f3e1b4c3b083e8842b026c04c830e8357085496a81aa842b06ac22a81a90836332c99f874f0e66023466d81f5189e4d04662809b109a2df401982148b3f0bcc5be44bb96da30545ff85cb0636000a233c035007e2db2097c44d0896111c1f487590ebe1a2438e812e88ab4bc40d441ab805e06ac5dd43918bae1cbc8a541ab805e01040468bd103520e445b481ab18810e4601781a900820e7405a82f317990e3e223838f0a3d06ae39086d503550e3e1a38b0885ff1134223813106d62caa0a9c4490896111c589836b162d00be046802f02a6)) (q (ReplayFast.packedGroup 6 0x33dc498428395322d52138c353004a13e423640aba32602aa123c1f72251085610a838d073e371210acd73071235d2107c4910c5906ce2f9803d0f3e1d5c36884690f02487205dc0eb017506ae71c806a83530d4c3c692f3254d067e9b88595230105ce17a84ad0a9105b627c8157847210920a9c5710736396a0a3c35302ae051c1a7834905c20b9c174815302da110c12585a682db07d40b684bd02e505d60308b5082e709cc125809d21aa13a20b6c353004a09cc2a98219207a43e40c285930496027486a831720121da44c4415786920b8417480e921f228040a3834f05ce054c0f08d3720b6077412289ec828f0d2417082e705d20d4c0ab80e9229e43e404a8099223207840a3415785c2093404e818082a708e41738424827b087431483148263031c0a8412f9ca23a240d98e4681071204041412d80664b12094c271119a2aac4774127907201841bc411782ae21d2086cbb9002602ba085cf4712cd000e00185aa81f7000c92340f780064812056c0030ef902ae00186c4811b000c0ba407380061dfa01fc0030d9100be020803d1cb5003672d8e5f0636399a004c4b71d81001625282970915000e0028003073e01ca001c005000600340178009197e012c5dc83b1024d0026170800505d22df499d8ccb0bde00342258447007e0024662833b21160fec667839b03560fa201fd2610e6d00260069341189e00240fc8cda8013001422684490a0a0c1c0038eeb0d321b3492f4005800600140a9830f17e500160028009001a00bc1da8049174d00260028003001a00bc5fc800901fa03dc1498351007e0e1415280af1a920ffc1e8832e807f0d2c17f8b5280130014017808d16da009460a80ab08220eb4004803e815702ac0128c15068e00141528c0b064a147a055c0ab004a3052055c00317f22d4c002844d088e02ac09882ff06d60e5c01f831b160102ae0018bf90896111c19d82d717fe0c6c58940098e561cbc2eb4005800600145fc82e90011023600182e917f10026002846700123012039c44b088e1d6c0f240098896111c1c483e90892112c3ac875f0e961c748468360800b431400683850301000e001800905920bd40018005001a00bc226844b008602340558d29182203ec1da8117003a01cc1678051251a00aa039c003001a02ac0468c11000a34a403986890e2e079496a83971a7102ae03992490e5a1b542498d26811b01cc1cf84a1025d01ce0018009000a00340178ccb19ae492439687270daa1ccc03983ad25aa002c5f98cc52682313c0fc92df06f501ce004800319ae333c0398b7d01560c045f940738012000c66b92490e4e1ccc00682151099000e001800905e601cc5cd8cdb0b9617b4396407383f60032001c2f3000500fe0068bff0016302a001c00900060e1401f812d16f900fe1c28005093200fc19282b70e2e1a24046846a807f0e14002802f007e119c15e87170d12172c5c583ad171d00fe01783bb076a348a001c02f094a0024002800d0006332c5be85950b961c9c399803f199e002c6629341189e067c921403f801200340028ccb041e02ac18f8bf3198a332401784a5180e100c12a9242800700140018073171600fc1cb8325071d01ce00184990a4a0014164800d005e00d42e586890e2e1ebc15e832500e606740568d071a462e7404d8cc90a5230148a7825500920d4441d8b4a815b01cc263819d0b961a2438b802f094a00342ca848b173a02b400592d5097502b60178595033a00346868c0b0136147402490d3180e453c29b840501fa0baa039c5cb0e5a1a7c00680ad0216002c039410b8b961cb434f8345185502b62e5872d0d3e00141a28c3080e70d1461b403f801a2e2c5c7800b170900ee18c80608007113422584990636175c0018723059e1c5c844400985de00bc2568005001a401c1c283b1025a2e2a002c005005e00241c2838d007601cc086803e80130014004874d0e4a02b40968b7d24920bcc66b40ad80121d3439282ed05de06a2039c74d0e4a0014017902324920cb466b4009800a1134224844b265e04341b18361001211a416a87290ebe00bc225844707ce02b40858bf317d20bb460885fd00e5042e01783bd048e3242056c02f007600fe1239023192100ee006802f07e62fca002c44d0892112c1c4803b06c60d84002813c80771134225874d0ea21c9438e82cd059e11843d2400d815a042c0b9803f001a00ec226844908960e24094836306c204f60048465222a0b3a094c00d021605cc0568389007e00ec226844b0e9a1d44392871d230e0b32056c10b02e600bc094816d015a11741418153001a30141cf812d027a0f6a085c02f025205b4056845d0506003401f844d06760d44012810b1a5a0ca44b7410b815a04a419d816d06a200940a9800d007e11341c4933b182a0ca4085843915f50a0e1fd833f054105ce006815317f20e7c056803f068e0d440128cfd26760ca428f8cec82db0a0c09480ad089a112c1a38351004a05b457d851f02e62bf2141c153054a0032094c153001a0a0c09482a5873e0e5c6054129807e0a0c1ac812926621c8c38b82b9001904a6141835902a6003401f8449088e34345ff812902be10dc3b78714850702b415284390822054c006803f05060c7499880610e461c5c1af8309073e2f82184c03f001a0c7403080ad007600bc2d286470c8a) (ReplayFast.packedGroup 6 0x1294034853b030a05e40bf84c7033a06c42ca80af075a0cd41c18385111a20cc86d903d0af6049c513878d117106c60a08069033a07ac0e1878d098e013c034853b030a40f40d881c883d707d40e1c5230385074e002913a836313f445c81c0820313f489d853b000902e67268a26816b0d1c05a404f80d2013c89d853b000a14ec0348111009e074c103818502f202e40248101004a081c0fe81b107ea081c0fe80610363403c920854a817306740888069005614ec02781d3098e072c0a48207227607ac84080b9094607f465c928d070a06c451340b9a276067405c41d3a2760674253804d017300ac0f580b8809f0bb40f8804f03a613f408880690a7606140bc82e7036215a41e141b1833a0124015809b251a0e140fb85d900c2139412190c525aa36cc7c28f891f1e3d4401981b083ef0674024802b01360d5c81b88b883e3074c0e1c53b030a05e408081a0809f074c034853b033a13dc27e811102f205fc0e1814904de013c02682e300564a7c185848103e211ea027c18502f23c2c8628397070a3c441e1804f1f15070e17681c31e1616a4862839d1e2d070e78787711e1507067858393218906fe3c692f2834300942a8407980f23ada0bec95d12f221845b3896e825f3a2c7498505025d056e030895d12fa0a144ba415592ba25f412d8974811f10e404741338cee19c45ae40a7807a0bec03b40a3820e3fda036c5d9004a01b400c84750266028c25582ed05c2185485e8b33058e004c3ea807b26e205fc90b8d48814701b400c8133009e07ec05182b100c20fd2051c025010e07ec146806d003204cc23a85eb08ee252c02785d9014639d480080a7123504ce28a923b09064092053c1f722f214d40d190d50da212a437f81df09be09da051c90b192a11dc292824f0c2a246c492892b094648b464990e1247620cc51a401980da009423b894b03ee021c2ec80190952077c05181e1050d0066012808703f634bc146806d192a166c02785d901460f3c053937d17da49ac17a801905be45dc0ee40a7810e0f3c2ec891b1256465c23b894b050e07dc292824703be195c255840d0532114c2fe815481470094043828d03f61764342806d08ee252c0fb80e1009e128c17684830f862dbc91d81df0a26075c206891102ea45e41a09279070a06fc4428a0b00a241b2036c0250a821764036815b14f6091c28980a305da48ec043804f051a1034488824b01220a04124823d04a619ac93c92fc80db00940ad8a7b048e150428980a305c20bb491d8273010e013c2ec85eb05fa0244146840d122218347ab92d0809f009414b8087009e176422183af252a10fc64a8385077611dc03684a3105a0a3a036c61501c2021c17a834b03c2142c2aa81c30f6d013e2ec81fb142e252c64a804f268a133c663404f804a021c0fd85d90886013c50b843f041632ac0fb828d19ba029c015840f075a174c4a58d2f06960a5c208852504a230ec0e08a83056e134c173806d1a4a0684334890b026626b4156817d12550ade04386150a99082e289927f260e082a14bc025010e17640ad80a308860eac21f8477192a48ec147d1a5051b07ec671428786a617a449588f725da246c853892484e325044ac415f8216198c112876481734c5c89d92070a6211ec900924481071a9435a815f065602e202dc6f3145100162bd805b0472154c1a9801d09ce0a340f6800500b60a1c11c82710aa60d4c00e82e709e2139c1768349069e0a340f581ed208e122c041828f229e13c42738353003a122c11c84fd0f6e246c2f288b10f890a3e1a49047069e0bb411c81f5201e2f12146c353223207f40bd818508ad016e143825105e60bb41a98271094a13f41a78553052e007407484c7091607b4143805b20b61e72143c4fd0aa60a1c17982c300364c5c17680e8850f0bcc2a9827106a6007417384f109ce0bb41a78bab01d2099410e8243048a18a45e083c5237902360a7808d0e0a0a1a0fcc28f05160a3455640e3925647744934047887e05bc90b403b808e3a1424d803b1cf20bbc15c4047890e35c40fc803b81c63a0c72c82bb008e3a1415b8de500c20c7473e851524fe2fdc01d80471d0a0ad41c2837510690aee02382391d090ade02381fb1d09038e0238e850aee43141c2900519d6181c30083a6808f1264071908722ba011a071c0e305e63a0a071c52509a60b2201dc0e31ae200ec6f28e811cb2018419381f99cf20bb415b84951d05038e24382ef05d20bcc7428e79057639ea01dce8103f239e407181f91cf23a042cd8c531cb200ec73e40e39d0a0c9407141f985da3a0c0fc845f0be60b8473d82ef1ae20bb46048e8283f33a041678e7d03f2012c2568bb90762101c204862b02ee05fc16a81450b323a120fcc2ef1ae20aa41768e8305aa3a148ca81f91c9e143c93182e11cf612dc1778d712506488c73f83c907622f0422f8e6b0922341216ac31f01c50b3e9a882ef1ae20b8473d82ed066e3a0a164c2e91cf60bbc73c8e8505773a0c2ce8e58808f126415d80470579038e0308e58808f038c1c280471cf20ca418d83251bca39f4740800b0c79011e22f8bb9008e126c15ccd71056f0b848f18e7a81c7169415b82ed05de0b847418d7101c639ea15bc3851cf220d46848329063637940058e7c854b087c08541bfa0aa06fc16e41a1898e128c0d042a1927a)))) (q (q (q (ReplayFast.packedGroup 6 0x27e04f897700c2471c891895c813f01844be890112ba305c38587910e221d1c3558351262a218404f80e9015a25e433687f3068e25bc0be8545019642e459e870f016214b45c484b7219e1a642fa83650c6d027e04f835101e6218204fc06112fa2404218897112ba305c384841f12ea023c4b980e9015a25e4336897b1236449c2e7895101ee15142a3896f013e24ca079c06112fa2404208843112e2257460b87110e8e107c4ba80e904e602b44bc87f10d0213d41a3923309d625bc0bb847922420bdc41940e9920225f407485eb06a221840798975083e04ba079c0e901e625c42e2806112fa24044ae8c170e221d1c1a88861015a25e421c9233068e05dc4b7927b2242134c17b8158825f01844be895d182e1c2c3c887110d7e02b44bc866d12ea05540ad862116f6058484a80b1181903ce4be8901086201844ae80ad12f219b44a886230fb20e8414d40e992f624044be80ad12f21fcc0308351068e21844b7895d018e1514336828b182e1fd493d92f501e61c4438484d709aa149c058874706722e2434b86990d8e0d942e6803e815b01844ae80ad069e25dc33e80e904e604bc48d813712f6449c5e285f1050646642f0905512de25d44a88933035a189c066413784e62cca097c0e904e60d3c2c340e9869e25dc4ae806120e61c443bc895d069e25dc33e835310c2064c46240ad89fa246a03ac2ef05da078448d405fa06a0c5a012c52f0a65003693382f3010e009400682ef0086017c124809900ea01e46d28fc88133018410d405f9f4601d40308f12801b017c04382ef0046009400681cf087a0fd2006c08700460bbc02f8ae3004a0ba404c849501d2092401781a70d961b7434486d7001a3c6c75f8f2318de3b5c78c902f1cb63e1c3f690b71f660fbc39c81b30ba208242fc822d0c4a163c056400da28243141cf800c81d3134c0ec405f810e2b8c04c808b05de008c02f80250492073c24a82e901d21b2c366868b025e2fdc1258186825f04bc09b84b904022dc477941379da24aec765412f8fda3edc76681831ddd03a68c4837b025d017e030808715c6025c04a8099011633fc177849509a6008c05481fb09ca0ba409b88b900c20ba445684e503fe40f48d0865d00e2117402f83d525aa00ec074837b1dce4dcc3654137a232212c0da8029193210fc221857d239219a43b286f51892042a093c39f007503a67c78da50075036e54682a1224e20fc47d81e9128d01b68c58d90809f074c0744015826e0504124804d002a012402784430ade0114121806d26222944211817480db0fd406d9126809f01240fe8015009a0d1c8238459002a0114026824904860fd448d81e109fe449c82d879a802b01140268049002a004400784db0492093c02781d703c213fc8aa81270aa207f4036813d00c20d1c82380c90bee096445c413d83c213b409384ff035607f427b91550d0a110c2778521027a1a6c4c3406d86a20d2c2218100809f01241278249001e005400884db008a0134092804f06a60d441a5844300da04060a181fc809f00940fe81e3029603a40279159069e0d24936881d00c2411c7df892a809f4c5c2788101009e44ea0a5c0ff0a6a1a4c0a4814b136626f41128872829710c48d84149910e28bc1128a388287411c2774141804a04ae1a9806c824f13fc00c412191ce3a4c1d08fcc823b01846c7411ba032481c6954103870a2ee4354402989fa00a2069c5fd22e102e61d0820e803308e400c4069828e0bd2027c2370bbd006e00d898b0442258200bc0170076040c925401b8a7a102a00bc385002e006c02780690242401c41a4069802e0942027c0170076129c034401b802e0e143d480130aa2094409090ff1069005e00b87a90342006c98b8385009e13fc9b2404f802e000c009859702ee0efa00bc04f01721294263801b039a034c3d4800319c6165c00b85508173006c26381cd009e12940ce80b90b2a07d40ef40b98c7a0e140099174809f006c263804f039901a696d812104a1013e1c2803b0026013c0cc917525b632f4684404f81a60a4c1768834800706740bf81790a7601a402780030172047498b87a906ba07fc09381bf04d20bb408d8834824f05e4001804f0a760614279811d02fe05e41ae80b90202000c29d804f024e04ac26981f5222e21944c5896124f625fa095c03b05da094461d85a125b5049e08e87a90a76068208ec2630006013c29d8250820301a408040b98006013c034853b098e02e490481ca8173000c02780690a7606140bc80b9036e094408e8841187648f41e282e322ad02e6001853b009e05e40bf84c724120a52001c2ed094a169429d804f00d206140bc817f033a134c05c814902864c5c3d4835d09fa209c0df8595034213fc0e085bf03ea40f42a1863d1316000c1128864800707e45588ae5157a2b9c2e886730c46000a05cc06901724c5c252818502fe05e41ae88270b7e14ec0bc8069017205fc1ae814b023607fc3d4804f0c7a14f40128cff0aa102e6252817f098e06740a08127036214ec0bc80690a460504252804f098e0674095863d0386156414f85570a2206a427d80b883871294095864f0a76131c0ce81c30fa504ae131804f0a7607ac09590ea83d706dc03581c08387013c034853b098e155c0e480b904ea01aa0d8c595015e0eb41c1848b0a3220ca093c2670282) (ReplayFast.packedGroup 6 0x2162107c00310d5082e00188668413000c42d4201800621ba0fdc00310fd07a6001885483bf000c47941c18006217a0dec00310d106e60018356803b000c00e419d94b226dc52e8b7b147d050e88281a681874264001818f018619d4112898b02860f8412c41999ec20cac8f8418f83d221920c3d1d5081905e60a091f882ef434400191b306ad04f60a08561092a13743c586d506f6497c6bd4131805e04c428688511d8104c601790f51d7d04560a091ee820b063c5bd81790646459a07ecf4b1e9a18cc7a240a1812e02840fe40e98aa61acc0118085194d03860a0913c80a7014c082868681a3134c13985fd24ca032a02ec05d0f090246200843e810f0454672890480f7127c0cc4051829e05da00cc1871b9a0e846b94017830e3362001c3511216005c001801900a2034403d80e0802f24ac02889ab010e02440f084d301a201441a8890b06a6077c552894d002d038648b895b01c22754109842b04e2448c55292b081c323f4109842b1282448c5528221125d03461a880511216000c00c80d113a62b0c5178ac1157646d43bb8797010e14bc40280e90b4a190c1e784d305a103464b683511216000c00c807b8c4603a42e0890080a311d4001805100f610ac1a8890b0b76245a03dc05106a2242c001801908ea26c4311813c80a311d4495401980060d444858353121a06742e0835312ad000e00183511249003e297809e8007021c23a81b90382075c0f084c700060734269835112160d4c1738bab0261000e04381d703c20d440de894700320d4404381d7037a251c0688051001e03f4001807b06a20d4c0fd83dd068247aa001c08703c20384836800283730d440438aa5128e024400bcaa50fd6021c0f081d7037208043c68429002d080604381e1003300642a841fb810e15a40f0419d86a626a209ec0e9120102de6ee8d65016e3742095c39b0732117a03dc1fb0412080403d82e102560bb41a89165010e04f40ce420985da01ec100861504e6246c495891906a2242c0be900a840f3d3c7a581b31ccd08060fd835301c507ee04382ed00f60f3a0eec98f134901ee12584ad05c20d4404382d903f6401c69787d500f607720fdc07505b20bb40be8353124e0b840958351076e07ec2e2925a83f73e7478885651f3d067e2ed819e832f065c02f41eb820e1baa0e3c48f208611c20b3c6cb0a0e4dca099c1e1019504c6331810b02ce1bd202ac13104d5002e12580a721aa3abc1c2800b00a9024e27e904c80ab0504090818721aa3abc1308385014e0184139823d03ea110c22083ff07fa015422f843b1d1639442c1800d03d603e4365845d08b645cc36e84b10f5a07fc10090f320d204ca02ad0d51d5e0e14053844107fa0ffc22181f5047a05040c3826104e60e847dc80551dea0aa4084800d03d6024c6e686cb08ba116c3fc86dd1da61eb409987ef03fe41a2053c0610282029c0fe824b1d5e435426682ae814f029c030814104e607f41258c65208e22641c381ff0a7a071c0e781d108fd071e4dc8a4114c628cc447818f0193053c0e340a780c205045a4868f0cbe1b4c368871f0f02029c0fd8bf7047a092c3ff83cd0191029e03081410cbe1b4c35a8b490232000405341fba3b605041888058818b031411186e083f3449c1bc41f784a2098c61d41b5836a29f437181b5157d07c624a85b50f6107ae07c81a683d323d443741df9352059c49f40b58326063c43f405b80c20f942198116800705046df811d05da0b9c6d992031b6a0c9418d8d5d1b7636dc04d8cc90a5209540e98db900060f2c02d80b5043a15ec331852f1331016e0a0811d05ce36d417692031aba36fc6d983251b760c6c6db81d31b720f2c00183891992026c29482550b22130c12981df04ca016c6d041df8282047417692031aba36fc6d9831b1b6e33241928dbb013614a412a85910006130c12982e71b6a074c6dc83cb0db635fa001c141023a0bb46d992031aba36fc1928dbb063636dc0e98db907120b9c6da83d7000635fc3a082451b41074e1d6800a809f0d4c613804e8263000c13640f381c203cc47b892302622472046c14f011a44fc05541cb828207f20e3c0b302ed070e0c390c48383021c04841538ae2054c78f4189893612fc586417982f2305a08bc117031106fe50f918923ea3a4208bc117139906d68068a81043e22d20d8d19d21ae466a0d5caa32335053627c84fd05020b9c5d5834f029902be057827a835306ac02282ef1f9a06a486241ab85de3f3409090c483530e145d392ca833b474c30a80ca8333126c970409184960242058cab30161064606f8e4080bf108c532805e83070634059802480d701c4035417d91ee10cc4954179a15644da0bbc43323fd043e856810e82cb2a641ab410f9ac6347c6ec40218042043a0b0c5fd019501ce3c8807282970c945fa4133838e052a096c67b026504361d8810c80fb01f461340f9808204b2013c02701f1056e239821082b30e743e8415587c608720a5c7fb0751050e4ca822512c504f60488280825f390406f825681e7215c05988f68197295409e8897149203cc536812f14e229d429780cb068e296a09ec0f306a229b209bc575223904be079834f14d903ce4df8a75147604bc5388623032203ca097c9bf1476053c53a866f06a6225c3a28a5481e72954074c427258102c620c81651405)) (q (ReplayFast.packedGroup 6 0x19c0ed4081828200a40e88275042e08640c2865d110101e603c84fd04ea445c0dc407984f2076c03381b9058615840a3844300be0b3c03c8e8f12523a6203cc5031f524c147ed4071823e0dec28186cf1f523f3c2448fd880cf445c58a40538182026c04a8003008e09241348277028209fc029824b047a09e460f829d033600a413a808103a2050425780d900e206ec32e86570b46117414b83f706f9014e060824b04e60034001824901f2050413081a70d9a1a2c0a0800304c2011c13f809b012e025412481f504ee08f413c805300ce09d406c80710cba195c2d1815b06da1102038c1410102209c0e884ae80cf026c0308141023e0f1c678801a80a701842b0911909fa05bc01487f70ba6073421f891109621374051400385da01c402d808b050a0184023824903ea09a40548141016a07fc88b901501b2020432e8543035a073c0db80c700ce0e1403c8003020e3be47f590b10cb23dfc1208ffc80070e140a08003092a0dec36586dd00a61eb46e980b921623fb41208f7080a705046c480b921623bec1208ede80070e14247856504e600f41bd91a30d961b3c00186dd0dda08a40298be31b0e02e48588ef704823b72029c48f06f61b2c01e85650552141423887b50ce21c3438886f70e8e014c5fd80f116762ad40b891d680a700f428d805301ce0ce459d91d7156901e6142814100f202c42b2848f017d019e023805b016a02040e781ff01160a14030824903ea0504803848d00ce01e40588565017f02fc6b5851b207102fe28390df03cd02c66bd8ea51cae194492f406787e602d40ff828500c207d40a08067020e3ff405f8ef880cf05041348249008e0184142805b012e01c405a901501b2195c1f9900708e602c420881f50cba031c88b82b5015209cc07f806702aa09944868957135203244b4415581fe1594198873f0e761b0438987b924de05544f089df0b5a18ea0aad2bd02c5019e4c5856506620abc39f86c10e26058c93780668163103405883810146132c4c585651d6606cc7fd40c78096156c1f9860e816b09d4038c05b012e0a140308047028213f40ab816f0052485c21f89110146125402d8097008e07d404a91190ac20bbc3fb827903360a542588c46808f011c17681f500e2057497691170572092c03080b50046092405480c70a6a0f140aa85eb00c2092c15c80c70822050407c8927218a14bc33685bd1f9a1874909415582aa011c125824904d214040bb8bab0501057605a834f04960274221415585ce011a063c141024214bc493404780e2008c12480470496051c493814105c2031c22f81491c5e15947494149802e431474840c7924e00f40639305074206cc7e481891b91031e01e826102ba1b4c38f80c702420af47e640c78aca005c0c48dde808f01c405a8023008e249c030841101520ae40a4852f0cda188c92b85bc808f05041a4834f008e0bd2038c18d049201c40118141017a00bc0d386d30e3e092c06341459b22142475f40c79f8224140f28d911cb602e4792407185c202d40258bc900b605040c680bd0046092413b80c7200e11bc0d7837b0da61a740a88155039234d45d0814508ba01c20aad2c91dd505466cf81b31b35031e0c680b5028208f41d5805b012a012c5e48285056a1044134827701520b040ca804708ba10e41a7845b053a06744938155019619cc063825904aa4a9412d40c796ce031c4d98a3d02a2290a023c05b012e0a1402381b882ab340c0b58154831b0bb40a0824b226a092401781a70da61c7c05a802304d206347e081e51b22092c0a09135005e069c369871f1f8207940c48f22831b092c0a08d6d1cce396c39590c51cbe3d0c926848106e602746474153841a367205ac0b5049206340a98ae102a605f48478a4e831b06340be809e831b092405a804b0206398c858823d1e0502d6011824903ea050403082d104960634142805b012a0bb40518495016a249c0ab9119019617cc22f8ddb007a432c28d8ed51a563f6a05ac56507b202d405c8eb2831b092c0308249078e43544dc822d031a09cc5198a410192298a16ac26101f2069c369871f05aa0b5c7588b9d1f850b5e16b8069124d0b5e2b282db173a3aca16acdc71b4a35da168c17d00c10b3e1d289fc816b05f47fd4003800602d20dac0030369057e001815e80b7000c9bd40218006016a00ec01d004101ae001806a836300740d84165800605920a4c0030291036e00180da8343000c0d040ff800603fa038c00300e1051600181448593000c1a142c7800615e2161c0030b4d0aee00e847c822f000c08b42b980061a4a0cac01d03290ade00e83f08253000c094406580060192158c003077d0abe001887a855b000c1f242a180060fe214fc01d09b507be00181ee831f000c0c7429b803a20ea031c01d00c5022600e80888533000c3b24297803a3302149c01d1cdd0a3e0018766851b000c8a7428b800635ba143c01d1c690a16001935085070074186427b80062a3213bc003184d09d600188b884df00748ec426b803a2d12134c00319fd030600180c08337000c0cd426780062192132c00310d9098e001889c80570074015425b800621ca12cc0031111095e00188b484ab000c443425380062172123c003113d08e60018862846f000c438422d8006223a111c0031181087600188928427000c42b42118006) (ReplayFast.packedGroup 6 0x13f42b08349069e051c177802f001200440b680a900fa289c2fe89ab1346260c48791bf0401002604381cf001100a60088003028213f403582ef25be0184008814702da00a4021810300fa15840ec819b109a499c13482b1012e024c3f4891100e1024e2078371030e07da035c01100064552008c3490192024c03585530282158406c81fd03da0c4c22c80112282028c6f940c981924554139809313a2050427e92df00d6047c334834f03fe01f42b081fd00c20d248238119116e146c3bd91a30d9e1b343b486ed0d1608a427084dd01ce03bc26084b509661c44384874706722b2c07b8b38819302141a4809309fa01ac2a9834f020605040fe822f208e1324655891109de1f145a840a3860a3c6a049c2d905c2024a04cc43f154205fc90b409385de050404981fd0692411c0308249047a092c04c807d092a40042b0877b0d9a1a2c27088d90be63f541918e2a8133400403e81410ef604f436884b70f023f8474e83cd1ed1024e03e8093091e01ac0ff85610692032404c80a31ab103266fa91110d961b3c36e878f17d6179c76c90471e4d028e24789208133123c3d088d8812701f40a085611b3a146c797406b80fa05042b0806b0132024c05182e11e5e125446c878b0daa050a051c0c901460264035807d019a12dc07a80d51be903d603e84b70ac2035479383230609035627e8604819b01f42478093013201ac1a784fd022a158426e82e10f061e24344869d019a35646fa928300ae0b4c6fc8eeb079204346f184510766261a066c48f0f421372004c4b9001103260a08792816b3c546f883231e19028e035915481330264049c06b0125027620881991ec20c847cb409980d64554125809d09fa0264170806b069e045405a807d092a15840518c570d9a1a2c27088d90be63f6a04ec4fd01320d3c08a81030822244402f8129040a0a9437a409986b60262035c141069e01ac0fe817901920d2417482ef208e116411a8bc5070a2eac0fc81cf013903260a0834f00d605e427e811506920ba41778101016b110c21f91c90216279414c406b85d20d3c0a081fd00d60bbc6778bab06b63264886406b8c9e13f40818a130a9e2c1c174834f05de02d43c3806a816b0d3c0a081fd19de193c27e8103142611643c3809d89fa045403e8561046a2f141c2809d07aa0ed409840a3892a358c4908e24813303d405a827d02f213f41778d030fee12b4091407d86920334033811d0146018427e8141019a0644170834f0132055c083807d1fba110c06483ab01a9047604c800309fa050405180610692019c0f540a38132000c0a084fd069204746fe8f4b0ac2072c82380a2823b3d2c3748106819b000c04c40a3860a3cda04dc09b018102668aa84fd069e02640a0834905de028c93386e8814701640838feb0632028c36c8442813313f403a80988077001c179803a809b001403c403b8076001c7858f8d02823e3c2b289e31f1a0ba48858f8480770bbc003c14b02ba36f424d811d1b66056c6c1804d1aba012c0b19023177200ec17083b106f636d46dc85030d960a9c25b83cb0ac6159436e86890e6a0b4c83882cd0b12161400380cd17c5058e0ae8dbd1b8218542f98132809b05740268dbc82bb04741768db282b701340fa8d5c809b013408e8db302b62f246dd832b00e9056e08e8db305c236d488886cd0d16126c3788dc0809b056c08e8db3009a00ec17085031b69047608e814b828236fa08ec15d02960a3c6db831b0239057615a815c82970ad40ae8db30076058c0a58dba82c736cc0b193051b81058e6d9811d063636dc0e98db90ee236ca0aec5251c2204720adc5651b1d055e083819101460c847f541558ade027a0a8c1411ee9041620e8104803b004c00e4029828200a20a2c1a91bc1047e0a08354820705040b740f582820a22041c1a103c100de01b808281e308840b440c988860eec1dc809c818f105c2fe85f71ff101b6880806c817f157494b40bda4ee032a05ac67f028213e4149857c8163176c13740819c023d3c88880390f2a1b4c792869d05c20bbc7988b891b3d01f68a882ef03d501e64898213043e2462033c1410dd1014e0b6828a80a3497c8bd81c6808f0c9404f402d80fa0a1a005c057017a467a001c003008e09240a0800b049607540e8802d04c23f048628144805b0bb4005c003008e09240fa823d0496002c7e0890501ea4892005c141226a09a4142805b05de022c00584bd005a06940a8803d0da61a740288b891e59014601e86d30d3a012c05c8b891e623bfc91b8103216100b6139802d1ada1b4c019869d05c22e2472e402d9cca003492f8d6c801705040ff800b005a01446b68e4b1cca059c92f4051817a00f40d386cb0da61b7434e8be31b022e24815402d9db6399c79c80bd007a444a008d1411e45002e0e788aa8007019c0288053008600b40088003008e09240fa8277047a092c005839503b5002e0a0827f005209d488b81ff03a213146d3800b0242431474990b11eb9002e0a0826100f2002c3f68d208017370c745800b031101e600590c480cf014c0218003008e09240fa824b00f10146029804300060184023824903ea02a40a0827301fe092c13f827900f200a4040806700a2243448188ff16ce07a2028c051016200944b6823716ce2612058c94f04a62d9c4a9405192ae25a402889a880cf))) (q (q (ReplayFast.packedGroup 6 0x5040f4809f0866015c29780bd041e19b41a38d3d04721514039826704a6188c2168b470f661ee40f1803f0f2e173c2ea856d04020824414805280e7015c05e820f013e14bc0f48433068e08e42a281411a7a070407f911d00ea01cc100923302f609fc12e407383d2027c21980570cda173c129862300e62d82063c0570cda07a488b81e3168e094a05ed2b703d21704129407ba2be027a00fc01f000d010e0058458807b390c9788e1e802b00542ae80dd0e9208c41758ca6805325b44a689aa802f005c0148fc1218a3c9479081b31cb5005e0a0803d00860bbc00b85650241010e01e86150086007c17785fd002d00f60a0807b003e0694366868b0da21e04862803b007a02f41778fca817b17dc00f403d803e050403d81a50da21e04366868b0076185402182ef029200f41e08225040100ee01d85f5208a30a201dc14100de2f3c0a2401f80de00ec862806f00760ad40a0801f073a0e5c05e8fa505463e84037803b25aa1e5470940bd80de00ec1c48397003e0e1415a8141017a3e7c7cc914125aa313480740bd817a011430540bd80de00ec15a91410f2a403c2e38c4d1c1902d62fb8f24806b03f401a40af8a5e0042002c005121902b600281b4814700140af4021800a008204ec005124d02660028164812f001406d4093800a04b2043c00501c5006e002801a8103001408b407d800a0ab203cc005107d01d6002828a80e300145a0406b800a198a034c00504e9019e00292ac80bf0014959405b800a1a1202bc00504c9013e0028256809b00144ab404b800a2a3a023c0051275010e00289a6807300141114037800a07ea018c00503bd004e0028a808017002c0a080108017004c00582ed006200e401b80311212010c1778d58808700cc17091711be900e6009800b05da00c401b83230072010c92f86d30da21b3434e87810d162e24023825f05c23ca479885f30b020e2c270852f0475011e1708f2680870c8c005804700860bbc12f8d94808f011c17782e11b25011e009800b05da00c401b852509b20202021c2ef1b2d004e005881320460bb401880370026378c6b6832324be397c36582e104be1a2472e92831cc1004e005881305da00c401b848f008e004c021804b04be478c6cb404b8646478c6ca401380160bb4018801305c237d2009c00b1792004c19182e11e5216bc793404780160bb40188525071a42c4122912a806348dc0184037806e0bb400582f91bfa041c12f8f3f2046204c73282ab1b3500de1768dfd22221b2c3a5800b05f2041c12f8f3f00523d34859838b1cca267c11f8f0480170bb429282e105de00dc6cd800b1e5900de01b803100960b845dc83b1070a408c24780471cba267479440478a4a00dc177828509a2054a01bc525006e04bc1708df505de010e2688d58806f0cac7a282e11e560bbc2688d98806b00dc0188dfd1e9a00a40a0801106de444401a86d10f0214fc79f825f047e3d142af8f04806f00c40a080111bfa3d3473290b30f3e0e8401a8f3f0da600dc12f8f44806b041c29c8f368063000c014c2ef0c2a49dc0994023800a06e2008c0231e4600441778d9c804700446ce804100463c541798f4b0bfa45c41748f2e80474bc47a7824d00450046011801120463d3c0148f4b0be60b846048f2e80530bb40084023804636740088027804e0b8479740279cce008c6ce803100ae2d647ac846508c244d47758f230d621a5c7a0868924420f2408640239cce00a47a5802305ca3cbc25b8035004e3c5201ace6700523d2c01182e51e5e0b14762803d008600d43bd917107c21a52021ce670052090410340359cce00a47a58c3f1e0d008e0118f2280530bc46d28f22804f00f42fe87568047369473340119e4612840088e67173a1c8436a84a1006a069a008c011049e3d3a008c5ff1e4500260538458800b0044014814d00520454002867f1fd10016002802900120a04335834f00121e72002c34f013e00a41398027000a00240a08561116e116403c81ff03fa4b7c4e881e3044e1da40114029815a009c0148043000a050480782ed0012045408180b500f2113c02980990f39010e0a08005013a06647cf40298052134c070800902c200a60148027000a00240a0856100860bb408381911e9603ac1644043800a00240a081eb009a1162014c02702820014008811905da045400280270022050408c82ed22a200240684027869200140334023937608745378c9b146d007e093803a800b0014008c00900450016001816d001200140278069000b0044004804b003e01e42a98005069e2e8408a879d004e09bc08d918e803f0044176810300b6025c1428075056a00242b080cb059249dc0c3834901e500460048011003e012c91c8bb90179007e8c6818104d20044004814100521edc48f801f225a170c05740299e163c540238f108023002403c8011000a051c0b94011801201e4002800900f2154c5d080c1002a0d3c28b804b0282110c16a400980221584004834f0886017c1348147005201f427e814122aa0b64021926725be05d409c80708053000c0084009801200a4124915480530044001834f002205b4054826901d200a4085829907d61dcc37a4029802200241a781410092093c27e915b0606499c0ec8147020601f48ab82830576065c0a890d9018e12c492c400980d600a41c2801100fa) (ReplayFast.packedGroup 6 0x30404d808b17c6005c3958c411ded005e5c482e71dd9004e0018009000a075c0f084c703ea000402480a9049e002c0198b0d0da21e04369871f0936049400680130522026c13b84f7039a022430580ff00aa09b41c2813b057a005c03e8081015a00840a780ab040646c200bcf251dfa02d49074005800600240f081d7000a06dc0278015010500160fe81e3001600cc58686d30d3a00040928c65000a010c45b8ead00fa02048d880ac800b07f4632801303c60004127800b00662c34369869d0d961c8c8a08005002e006c27740179712005a00dc411024a01f404080ad058e46c200bc01f1e3500160098033161a1b3c3c7849b000638847048df31c2e17dc03e80ad20ba0f0431780f08003000c0048033001a09440d186d30d3a1ad400281e1094a01dc5c48001009e0b9c1c28f9524860e340618f28800b000c019800d04a2068c369869d000a005c00c84a5009e0b9c5c48e89218a1dc41c292431d2d0066001800903c1005e01981a30da61a741768b890595002e00182d8800b000c00485b08007000c00581410022001412480a680170924005400f842a4312005c0030496070c00480050016029c6c8400b8496002400280f9161a1b4c35a800d0016003c00b80eb1dfa3f0485840179c42427c701400b800a029c72d400584920bb4004800b028200146ee8a1f0da21e04125801c800b002c1768009000a35e400186fd0da21e0436986b50d961bbc00482ed1aca00346d681091b362e4c24d81410496377c2af90b30742160c1198dd71baa2f9c2db875304be162c16380b701ca0232002c0030dfa1b3434586cf0f1e1b443c0849b001609cc125801b002e15940e5800503c600c40598c82802f00340048d6d1b1a0f346cf400b800600cc0d186d30d6a0bb40a0800d0016092c00b8f7f1d6e427c7fe4017892a050400580270066068c369869d04962e2400b82e11d39005e05c92751c85002e176824b0016005c0068e651e0a00647a6401785da05040c882f901d60aca005c0250822092c24d803303461b3434586d10f02005c005856516e2159c02884e1096612d42d680fb0099002e005809e804b092c01981a30da61ad4176800d004a00a47bd8ff9213e3ac2014c14104960094014803303461b443c086d30d4a0bb4006802b1cee157c22f402b85da02ec06f402985da00d2012c24b0066068c36786ed0da21e0413f8009002e04ac354806903fe182435c80ce802f00cc0c4801708bd007e0e28b3e803b003400481451bba35ec1e68dae803700340048d691aae0f346ad4019874242c2006c03f001a0bb40048ab8802f17cc0f84015804a449a006c243048a003400181c3001a00fc46f803f045607d400a919b00d247ac05a8038802b48f41e28eaf003603b4513400d847a070c0a082611fde1b4c34e86b5001203e401f81e111be13dc2a88015001a2e2401282e7006e01a478c4015801203e40308d911cb600447e08188801b357c6b98019088a003a004c2ef001209240048141007e0bcc02281d9001a0d1c00a860b027207f4088811300ca062c22e810102a9005600482e905e6050401f824f00de007c96f81a50d9a1a2c368878100fe01141c2829f026a431400a802d002e018401d8058802f3c6493b8b5f12090056037801f007e0bcc0ec92df03fa233c052801500c200ec0f540158086027a006c00905d20bcc1278615008a003409c801d130d00360118009028200fc179819b05d2093c30a806f003e01fc14f80a1002a004c04b8bab00550026177801704e600a41a3809f001a05040fe9047001100a6174803f002e0bcc0df86cb0d12073c0a0827300460ccc3a48029001a07f444c8043116e011a014c1cf00c2450410d8f1900ba3afa00bc2ef05e606fc369871f02824b7c00b806f003e00fc03f8085085e014c04f82e9005e010415e8da5009601e4014852f1d6e034c74e404b82822eac8d0805700260044194804a805f00fc017805780d241d4012402f805e3c640698f2080a7050415b9021217a17240f681ef03f9012e1c29099031e024c624402b978a0a64035810b07d61ab4242401785e610bc1748023009600fc042807f00de007c00b80530132449c13d894701da01e405f8421018a004c06c802b2081014e00b804b130d005e1748023009600fc042814100de007c179801722b616fc1358053013243b4117809680a72f14051806b015e0faa025c2f3007e02140a080171666408401182e900a6105403883df00960044112800e80a7067c06b80b0809707742978070804b03fc150802911f609c40128078808707f46328042808f242c033807d010216ec056403f807e01d4007819312560274043809f02fa04da009c04712ba091c0258a93138a060c0094047801e014c0234013950a270c53e801304c6457c53f4053927e01ec47c404f89fe014c0a08087002100e64b5890f13560dfc4ac4037835606c2018c037009e00c48198038805700ac1bb829a807f02745258259145e28f40c189b2801f08dc04f80570a5e00fc00781bd03d20704082914700d2031c11c403f801e06f40f4841f046d003e02b8237007e08440f481c1001e314201fc237013e02f41078141007e023c0398252807f027c05e820f007e10e4129814100e707a41338057085a1eec35f866d0a5e10cc5a381e30382186458d403f8416)) (q (ReplayFast.packedGroup 3 0x93c00c82ed00020024007800c800b002403080048017006427b8003009e00041768009000e002c087811900220d1c374401180460cf40084013800200240f9401183fa016c048852100c60052005c06100150036006801905da00040048da309ee013c4e881a30da61ad46b982bf216237141c2924280170004004806c800b30046c8400182820004173801880030004127800100220124002800b006609840d386d30d3a004c8628385174e3fd2008c001049e0014005803304c200f40d386d30d3a3ec4008401397123eb2002c00b00662c34369871f0d3a1b2c36e8001000600241278005009207d40f0801303fe) (q (ReplayFast.packedGroup 2 0x2b401085fb0bee0b1c3ed400d800600240f082ed04c2069436586dd000213dc0ff88270afe00345f1914c801b000c0048001000e440c6c281591b15002e001800903c2013c17681d70002001c00a81b700d236446b6839f223500160a0801909ee013c005800105da00244e881a30da61c7c002810f027e) (ReplayFast.packedGroup 1 0x1f8141000a07d4001800903c2013c17680a90002001c005828f051a093c04580950026003402f808100fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29224 : (runProg 6 (evenMask 217) (s29224,get4 s29224 0) p29224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h20 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4108 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1130,(R Z5176 u78 78),Z1130,Z1130⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3099,(R Z6958 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z179,(R Z4766 u78 78),Z179,Z179⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5451 u93 93),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6387 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7114,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1893,(R Z5792 u102 102),Z1893,Z1893⟩,⟨Z2695,Z6599,Z2695,Z2695⟩,⟨Z3589,(R Z7495 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5032 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,Z5995,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R Z6779 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3774,Z7631,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4246 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,(R Z5215 u20 20),Z1191,Z1191⟩,⟨Z2359,Z6248,Z2359,Z2359⟩,⟨(R u63 Z3127 63),Z7000,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4804 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1631,Z5496,Z1631,Z1631⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6436,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4931 u12 12) u20 20) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1933,(R (R Z5813 u102 102) u126 126),Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6658,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7528 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5051 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2152 44),Z6028,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2958 113),Z6806,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3842,Z7684,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4606 u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u90 Z1318 90),(R (R Z5261 u20 20) u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6292,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3235 63),Z7034,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4856 u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u100 Z1752 100),(R (R Z5661 u93 93) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R Z7311 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4979 u12 12) u76 76) u93 93),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z2009 104),Z5843,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6695,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3680,(R Z7555 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z960,(R (R (R Z5072 u20 20) u78 78) u126 126),Z960,Z960⟩,⟨(R Z2184 u108 108),Z6068,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,Z6828,Z3005,Z3005⟩,⟨Z3881,Z7758,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1376,(R Z5295 u20 20),Z1376,Z1376⟩,⟨(R u49 Z2509 49),Z6338,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z7089 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z353,Z4887,Z353,Z353⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5733 u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6567,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3525,Z7422,Z3525,Z3525⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5005 u12 12) u76 76) u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2104,Z5915,Z2104,Z2104⟩,⟨Z2859,Z6723,Z2859,Z2859⟩,⟨Z3730,Z7597,Z3730,Z3730⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2245 44),(R Z6115 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3057 127),Z6883,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R (R Z4052 u12 12) u76 76) u78 78),Z7796,(R (R (R Z4052 u12 12) u76 76) u78 78),(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4122 u20 20) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1142,(R Z5183 u78 78),Z1142,Z1142⟩,⟨Z2343,Z6154,Z2343,Z2343⟩,⟨Z3110,Z6972,Z3110,Z3110⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4773 u20 20) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1553,(R Z5457 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6394 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1911,(R Z5798 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2712 49),Z6608,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,(R Z7500 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5038 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z2138 44),Z6006,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2929 49),Z6791,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3799,Z7646,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5221 u20 20) u126 126),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2363,Z6262,Z2363,Z2363⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z247,Z4811,Z247,Z247⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5507 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6446,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7159,Z3395,Z3395⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4935 u12 12) u20 20) u76 76),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1943,Z5818,Z1943,Z1943⟩,⟨Z2756,Z6663,Z2756,Z2756⟩,⟨Z3647,(R Z7533 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R Z5055 u12 12) u76 76) u126 126),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨Z2968,Z6812,Z2968,Z2968⟩,⟨Z3854,Z7737,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4634,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5266 u20 20) u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6300,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7065,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4873 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1765,(R Z5680 u93 93),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6546,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7333,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4988 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5847,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2824 63),Z6700,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3688,(R Z7563 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z966,(R Z5094 u78 78),Z966,Z966⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R Z3012 u126 126),Z6845,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R Z3931 u96 96),Z7766,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4746 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R (R Z5306 u20 20) u126 126),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z6350 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7094 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z364,Z4894,Z364,Z364⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5740 u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2680,Z6572,Z2680,Z2680⟩,⟨Z3543,Z7431,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5009 u12 12) u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2109,Z5955,Z2109,Z2109⟩,⟨(R Z2880 u40 40),Z6730,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3739,Z7603,Z3739,Z3739⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5162 u78 78) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6119,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3068,Z6893,Z3068,Z3068⟩,⟨(R (R Z4072 u12 12) u76 76),Z7813,(R (R Z4072 u12 12) u76 76),(R (R Z4072 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4158 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R (R Z5189 u78 78) u126 126),Z1167,Z1167⟩,⟨Z2348,Z6159,Z2348,Z2348⟩,⟨Z3119,Z6980,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z211 1),(R Z4779 u20 20),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5462 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7134,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4920 u12 12) u76 76) u78 78) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1919 u102 102),(R Z5802 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6618,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7508 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5042 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2144,Z6016,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6796 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,Z7651,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4502 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5249 u20 20) u93 93) u102 102),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2367,Z6271,Z2367,Z2367⟩,⟨Z3188,Z7013,Z3188,Z3188⟩⟩,⟨⟨Z258,Z4835,Z258,Z258⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6460,Z2594,Z2594⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4955 u12 12) u76 76) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1950 u40 40),Z5824,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2770,Z6670,Z2770,Z2770⟩,⟨Z3663,(R Z7538 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R (R Z5061 u20 20) u78 78) u93 93),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2170,(R Z6047 u88 88),Z2170,Z2170⟩,⟨(R Z2987 u26 26),Z6817,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3868,Z7742,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4718 u126 126),Z88,Z88⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5281 u20 20) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6312,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7072,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4877,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1788 u36 36),(R Z5705 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6556,Z2645,Z2645⟩,⟨Z3493,Z7360,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4993 u12 12) u76 76) u93 93) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5851 u126 126),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2840 127),Z6707,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7568,Z3703,Z3703⟩⟩,⟨⟨Z1005,(R Z5120 u78 78),Z1005,Z1005⟩,⟨Z2230,Z6095,Z2230,Z2230⟩,⟨(R u63 Z3025 63),Z6860,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3998,Z7773,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4750 u12 12) u76 76) u126 126),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1393,(R Z5310 u20 20),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6362 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7099,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4901,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u100 Z1860 100),(R Z5748 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2685 100),Z6586,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3555,Z7450,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨(R u104 Z2888 104),Z6736,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3756,Z7610,Z3756,Z3756⟩⟩,⟨⟨Z1065,(R Z5166 u78 78),Z1065,Z1065⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R u44 Z3081 44),(R Z6947 u88 88),(R u44 Z3081 44),(R u44 Z3081 44)⟩,⟨(R (R (R Z4086 u12 12) u76 76) u102 102),Z7840,(R (R (R Z4086 u12 12) u76 76) u102 102),(R (R (R Z4086 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4210 u20 20) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1177 u88 88),(R (R Z5210 u20 20) u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2353,Z6166,Z2353,Z2353⟩,⟨(R Z3123 u108 108),Z6995,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4783 u20 20) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1627 u30 30),(R Z5478 u102 102),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2547 49),Z6418,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7141,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4926 u12 12) u20 20) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1929,(R Z5808 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7522 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5046 u12 12) u76 76) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z2148 44),Z6022,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2952 113),(R Z6802 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,Z7676,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4538 u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u90 Z1271 90),(R (R Z5255 u20 20) u93 93),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2375,Z6280,Z2375,Z2375⟩,⟨(R Z3201 u30 30),Z7026,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4850 u96 96) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1734 u36 36),(R Z5637 u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2598 49),Z6490,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7171,Z3451,Z3451⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4962 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z2002 u40 40),(R Z5834 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2778 u22 22),Z6691,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3671,(R Z7544 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z949,(R (R Z5066 u20 20) u78 78),Z949,Z949⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨(R Z2991 u26 26),Z6823,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3877,Z7747,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4736 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1345,(R Z5287 u20 20),Z1345,Z1345⟩,⟨(R Z2478 u40 40),Z6326,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7083 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4883,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u100 Z1798 100),(R (R Z5722 u96 96) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2668 u36 36),Z6562,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,(R Z7402 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5000 u12 12) u76 76) u93 93),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z6717 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3725,Z7591,Z3725,Z3725⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5141 u78 78) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2238 u108 108),Z6108,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z6879,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4018,Z7792,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4759 u78 78) u102 102),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u90 Z1422 90),Z5436,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2530 113),(R Z6370 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7108,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1873,(R (R Z5752 u96 96) u126 126),Z1873,Z1873⟩,⟨(R u100 Z2690 100),Z6591,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3578,Z7486,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2125,Z5982,Z2125,Z2125⟩,⟨(R u104 Z2899 104),Z6745,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3762,Z7622,Z3762,Z3762⟩⟩,⟨⟨(R u86 Z1112 86),(R (R Z5171 u78 78) u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2319,Z6135,Z2319,Z2319⟩,⟨(R u44 Z3088 44),(R Z6953 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩,⟨(R (R Z4096 u12 12) u76 76),Z7850,(R (R Z4096 u12 12) u76 76),(R (R Z4096 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4112 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,(R (R Z5177 u78 78) u126 126),Z1132,Z1132⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨Z3101,Z6961,Z3101,Z3101⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4767 u78 78) u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1464,(R Z5452 u93 93),Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6388 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7115,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z406,(R (R (R Z4913 u12 12) u76 76) u78 78),Z406,Z406⟩,⟨Z1894,(R Z5794 u102 102),Z1894,Z1894⟩,⟨Z2700,Z6600,Z2700,Z2700⟩,⟨Z3591,(R Z7497 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5034 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2135,Z5998,Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z6781,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3793,Z7632,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4250 u20 20) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,(R Z5218 u20 20),Z1192,Z1192⟩,⟨Z2360,Z6254,Z2360,Z2360⟩,⟨(R u63 Z3128 63),Z7001,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4806,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1659,Z5503,Z1659,Z1659⟩,⟨(R u113 Z2568 113),Z6438,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩,⟨⟨Z455,(R (R (R Z4932 u12 12) u20 20) u76 76),Z455,Z455⟩,⟨Z1934,(R Z5814 u102 102),Z1934,Z1934⟩,⟨Z2750,Z6659,Z2750,Z2750⟩,⟨Z3642,(R Z7529 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5052 u12 12) u76 76),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2153,Z6030,Z2153,Z2153⟩,⟨Z2961,Z6808,Z2961,Z2961⟩,⟨Z3847,Z7685,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4610 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5263 u20 20) u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6294 u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z300,(R Z4857 u96 96),Z300,Z300⟩,⟨(R u100 Z1753 100),(R (R (R Z5662 u93 93) u96 96) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7314 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z2013 104),Z5844,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,Z6696,Z2806,Z2806⟩,⟨Z3682,(R Z7556 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z961,(R (R Z5090 u78 78) u93 93),Z961,Z961⟩,⟨(R Z2185 u108 108),Z6070,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3006 90),Z6840,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3882,Z7763,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4743 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,(R (R Z5297 u20 20) u126 126),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6342,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z7091 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z354,(R Z4888 u126 126),Z354,Z354⟩,⟨(R u100 Z1847 100),(R Z5735 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6568,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3536,Z7424,Z3536,Z3536⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5006 u12 12) u76 76) u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2105,Z5943,Z2105,Z2105⟩,⟨Z2870,Z6727,Z2870,Z2870⟩,⟨Z3732,Z7599,Z3732,Z3732⟩⟩,⟨⟨Z1023,(R (R Z5158 u78 78) u102 102),Z1023,Z1023⟩,⟨(R u44 Z2248 44),(R Z6116 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3061 127),(R Z6887 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4062 u12 12) u76 76),Z7806,(R (R Z4062 u12 12) u76 76),(R (R Z4062 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4142 u78 78) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1151,(R (R Z5186 u78 78) u126 126),Z1151,Z1151⟩,⟨Z2344,Z6155,Z2344,Z2344⟩,⟨Z3112,Z6974,Z3112,Z3112⟩⟩,⟨⟨Z194,(R (R Z4775 u20 20) u102 102),Z194,Z194⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5458 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6398 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7129,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1912,(R Z5799 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z6614,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3615,(R Z7502 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5039 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z2139 44),Z6007,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2930 49),Z6792,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3800,Z7648,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4470 u93 93) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R (R Z5236 u20 20) u96 96),Z1235,Z1235⟩,⟨Z2364,Z6263,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z7008,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4812 u126 126),Z249,Z249⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z7160,Z3397,Z3397⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R (R Z4936 u12 12) u20 20) u76 76) u126 126),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1944,Z5819,Z1944,Z1944⟩,⟨Z2761,Z6666,Z2761,Z2761⟩,⟨Z3649,(R Z7535 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R Z5056 u12 12) u76 76) u126 126),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z2971,Z6814,Z2971,Z2971⟩,⟨Z3860,Z7738,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4638,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6302,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7068 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4874 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1783,(R Z5683 u93 93),Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7353,Z3488,Z3488⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4989 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5848,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2826 63),Z6702,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7564 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z967,(R Z5095 u78 78),Z967,Z967⟩,⟨(R u44 Z2191 44),Z6090,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,Z6846,Z3018,Z3018⟩,⟨(R (R Z3976 u12 12) u76 76),Z7767,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4747 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,(R Z5307 u20 20),Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R Z6354 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7095,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z365,Z4898,Z365,Z365⟩,⟨(R u100 Z1854 100),(R Z5745 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),Z6578,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3546,Z7432,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2110,Z5958,Z2110,Z2110⟩,⟨Z2881,Z6733,Z2881,Z2881⟩,⟨Z3742,Z7604,Z3742,Z3742⟩⟩,⟨⟨(R u86 Z1052 86),(R (R Z5163 u78 78) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6120,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3071,Z6899,Z3071,Z3071⟩,⟨(R (R (R Z4076 u12 12) u76 76) u93 93),Z7815,(R (R (R Z4076 u12 12) u76 76) u93 93),(R (R (R Z4076 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4174 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,(R Z5190 u78 78),Z1168,Z1168⟩,⟨Z2350,Z6162,Z2350,Z2350⟩,⟨(R Z3120 u108 108),Z6981,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4780 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5463 u96 96) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6412,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7135,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4922 u12 12) u20 20) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1920 u102 102),(R Z5803 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6619,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R Z7509 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5043 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2145,Z6017,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R Z6797 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,Z7658,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4518 u96 96) u102 102),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5251 u20 20) u93 93),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2368,Z6272,Z2368,Z2368⟩,⟨Z3194,Z7014,Z3194,Z3194⟩⟩,⟨⟨Z262,(R (R Z4838 u93 93) u96 96),Z262,Z262⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6478,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,Z7168,Z3417,Z3417⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R Z4957 u12 12) u76 76) u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨(R Z2775 u22 22),Z6671,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R Z7540 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5062 u20 20) u78 78) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R Z2988 u26 26),Z6819,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3873,Z7744,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4726 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R (R Z5282 u20 20) u102 102),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6314,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7073,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4879,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1789 u36 36),(R (R Z5718 u96 96) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6557,Z2647,Z2647⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4994 u12 12) u76 76) u93 93),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5853,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2841 127),Z6710,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7577,Z3704,Z3704⟩⟩,⟨⟨Z1006,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1006,Z1006⟩,⟨Z2231,Z6098,Z2231,Z2231⟩,⟨(R u63 Z3036 63),Z6861,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4002 u93 93),Z7774,(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4751 u20 20) u78 78),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1394,(R (R Z5311 u20 20) u126 126),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R Z6363 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7101,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4902 u126 126),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5749 u96 96) u126 126),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2686,Z6587,Z2686,Z2686⟩,⟨Z3560,Z7451,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2116,(R Z5974 u88 88),Z2116,Z2116⟩,⟨(R u104 Z2891 104),Z6738,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3758,Z7611,Z3758,Z3758⟩⟩,⟨⟨(R Z1075 u93 93),(R Z5168 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R u44 Z3085 44),(R Z6949 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨(R (R (R Z4087 u12 12) u76 76) u102 102),Z7841,(R (R (R Z4087 u12 12) u76 76) u102 102),(R (R (R Z4087 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4218 u20 20) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1179 u88 88),(R (R Z5211 u20 20) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2356,Z6168,Z2356,Z2356⟩,⟨Z3124,Z6997,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z227 65),Z4800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1628 u30 30),Z5490,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6420,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3355,Z7142,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4928 u12 12) u20 20) u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1930,(R Z5809 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7523 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5047 u12 12) u76 76),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u44 Z2149 44),Z6023,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2953 113),(R Z6803 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,Z7677,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4542 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1287 u93 93),(R (R Z5256 u20 20) u93 93),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6282,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R Z3202 u30 30),Z7031,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4852 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1735 u36 36),(R (R (R Z5654 u93 93) u96 96) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2606 49),Z6492,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3452,Z7172,Z3452,Z3452⟩⟩,⟨⟨Z512,(R (R Z4963 u12 12) u76 76),Z512,Z512⟩,⟨(R u104 Z2004 104),Z5835,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2779 u22 22),Z6692,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3675,(R Z7545 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z950,(R (R Z5069 u20 20) u78 78),Z950,Z950⟩,⟨Z2181,Z6063,Z2181,Z2181⟩,⟨Z2994,Z6825,Z2994,Z2994⟩,⟨Z3878,Z7755,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4738 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1361,(R Z5290 u20 20),Z1361,Z1361⟩,⟨(R u104 Z2494 104),Z6328,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3256 127),(R Z7085 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4884,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u100 Z1799 100),(R (R Z5723 u96 96) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2669 u20 20),Z6563,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,(R Z7409 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R (R Z5001 u12 12) u76 76) u93 93) u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2086,(R Z5871 u126 126),Z2086,Z2086⟩,⟨(R u127 Z2850 127),Z6718,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3726,Z7594,Z3726,Z3726⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z5143 u78 78) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2240 u108 108),Z6110,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),Z6880,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4034,Z7793,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4761 u78 78),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u90 Z1424 90),Z5440,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),(R Z6371 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7109,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1874,(R Z5789 u102 102),Z1874,Z1874⟩,⟨Z2691,Z6594,Z2691,Z2691⟩,⟨Z3579,Z7488,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2130,Z5990,Z2130,Z2130⟩,⟨(R u104 Z2902 104),Z6746,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3763,Z7627,Z3763,Z3763⟩⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R Z5173 u78 78),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2326,Z6136,Z2326,Z2326⟩,⟨(R u44 Z3090 44),(R Z6955 u88 88),(R u44 Z3090 44),(R u44 Z3090 44)⟩,⟨(R (R Z4098 u12 12) u76 76),Z7851,(R (R Z4098 u12 12) u76 76),(R (R Z4098 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4116 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1136,(R Z5179 u78 78),Z1136,Z1136⟩,⟨Z2339,Z6147,Z2339,Z2339⟩,⟨Z3106,Z6962,Z3106,Z3106⟩⟩,⟨⟨(R u100 Z183 100),(R Z4769 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1470 u30 30),(R (R Z5453 u93 93) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),(R Z6390 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7116,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1896,(R Z5796 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2706 49),Z6606,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z7498 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5035 u12 12) u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2136,Z5999,Z2136,Z2136⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3794,Z7643,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4363,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R Z5219 u20 20),Z1202,Z1202⟩,⟨Z2361,Z6256,Z2361,Z2361⟩,⟨(R u63 Z3137 63),Z7005,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4807,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5504,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6442,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,Z7150,Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R (R Z4933 u12 12) u20 20) u76 76),Z459,Z459⟩,⟨Z1941,(R (R Z5815 u102 102) u126 126),Z1941,Z1941⟩,⟨Z2753,Z6660,Z2753,Z2753⟩,⟨Z3644,(R Z7530 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z5053 u12 12) u76 76) u126 126),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2154,Z6031,Z2154,Z2154⟩,⟨Z2965,Z6809,Z2965,Z2965⟩,⟨Z3848,Z7687,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4615 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5264 u20 20) u96 96),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2401,(R Z6295 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z7054 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4858 u96 96) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u100 Z1754 100),(R (R Z5676 u93 93) u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,(R Z7318 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4984 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2029,Z5845,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6698,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7561 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z964,(R (R Z5091 u78 78) u96 96),Z964,Z964⟩,⟨(R Z2186 u108 108),Z6078,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3007 90),Z6842,(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3883,Z7764,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4744 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R Z5303 u20 20),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z6346,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7092 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z356,Z4890,Z356,Z356⟩,⟨(R u100 Z1848 100),(R Z5736 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2678,Z6570,Z2678,Z2678⟩,⟨Z3538,Z7425,Z3538,Z3538⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5007 u12 12) u76 76) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2107,Z5950,Z2107,Z2107⟩,⟨Z2872,Z6728,Z2872,Z2872⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩,⟨⟨Z1037,(R (R Z5160 u78 78) u102 102),Z1037,Z1037⟩,⟨(R u44 Z2254 44),Z6117,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4063 u12 12) u76 76),Z7807,(R (R Z4063 u12 12) u76 76),(R (R Z4063 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4146 u78 78) u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1153,(R Z5187 u78 78),Z1153,Z1153⟩,⟨Z2345,Z6156,Z2345,Z2345⟩,⟨Z3115,Z6976,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z200 1),(R Z4776 u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5460 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6399 u88 88),Z2541,Z2541⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1917,(R Z5800 u102 102),Z1917,Z1917⟩,⟨(R u49 Z2717 49),Z6615,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R Z7504 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5040 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z2140 44),Z6014,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3810,Z7649,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4478 u93 93) u102 102),Z35,Z35⟩,⟨Z1248,(R (R Z5246 u20 20) u126 126),Z1248,Z1248⟩,⟨Z2365,Z6264,Z2365,Z2365⟩,⟨(R (R Z3175 u93 93) u126 126),Z7010,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z251,(R Z4827 u96 96),Z251,Z251⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5587 u93 93) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6455,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z7161,Z3399,Z3399⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4953 u12 12) u76 76),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1945 u40 40),Z5821,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2764,Z6667,Z2764,Z2764⟩,⟨Z3651,(R Z7536 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z917,(R (R Z5058 u20 20) u78 78),Z917,Z917⟩,⟨Z2168,Z6042,Z2168,Z2168⟩,⟨Z2977,Z6815,Z2977,Z2977⟩,⟨Z3861,Z7739,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4646 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1330 90),(R (R Z5277 u20 20) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6310,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7069,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4875 u102 102) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1786 u36 36),(R Z5685 u93 93),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6548,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7354,Z3489,Z3489⟩⟩,⟨⟨Z618,(R (R (R Z4990 u12 12) u76 76) u126 126),Z618,Z618⟩,⟨(R u104 Z2064 104),(R Z5849 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2834 127),Z6703,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R Z7565 u88 88),Z3699,Z3699⟩⟩,⟨⟨Z969,(R Z5099 u78 78),Z969,Z969⟩,⟨Z2215,Z6091,Z2215,Z2215⟩,⟨(R u63 Z3019 63),Z6847,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z3978 u78 78),Z7768,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4748 u12 12) u76 76),Z139,Z139⟩,⟨Z1390,(R Z5308 u20 20),Z1390,Z1390⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6355 u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3266 63),Z7097,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z367,Z4899,Z367,Z367⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5746 u96 96) u126 126),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2683 100),Z6579,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3547,Z7444,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5011 u12 12) u76 76) u96 96) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2112,Z5959,Z2112,Z2112⟩,⟨(R Z2883 u40 40),(R Z6734 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3745,Z7606,Z3745,Z3745⟩⟩,⟨⟨(R u86 Z1053 86),(R (R (R Z5164 u78 78) u102 102) u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6122,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u44 Z3074 44),Z6900,(R u44 Z3074 44),(R u44 Z3074 44)⟩,⟨(R (R (R Z4079 u12 12) u76 76) u96 96),Z7817,(R (R (R Z4079 u12 12) u76 76) u96 96),(R (R (R Z4079 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4178 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,(R (R Z5192 u78 78) u126 126),Z1174,Z1174⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨(R Z3121 u108 108),Z6992,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4781 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5473 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6414,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3327,Z7136,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4924 u12 12) u20 20) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1922 u102 102),(R Z5805 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7510 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5044 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2146,Z6018,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6798 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3827,Z7663,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4520 u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1264 90),(R (R Z5253 u20 20) u93 93),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2369,Z6278,Z2369,Z2369⟩,⟨Z3198,Z7015,Z3198,Z3198⟩⟩,⟨⟨(R Z268 u22 22),(R Z4846 u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1712,Z5629,Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6482,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z7169,Z3418,Z3418⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4959 u12 12) u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1998 u40 40),Z5828,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2776 u22 22),Z6672,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3666,(R Z7542 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5064 u20 20) u78 78) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2172,Z6054,Z2172,Z2172⟩,⟨(R Z2989 u26 26),Z6820,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3874,Z7745,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R Z5283 u20 20) u102 102),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6318,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7079,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1791,(R (R Z5720 u96 96) u102 102),Z1791,Z1791⟩,⟨Z2652,Z6558,Z2652,Z2652⟩,⟨Z3496,Z7394,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4998 u12 12) u76 76) u93 93),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2076 104),Z5855,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6711,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,Z7588,Z3706,Z3706⟩⟩,⟨⟨Z1016,(R (R Z5136 u78 78) u93 93),Z1016,Z1016⟩,⟨(R Z2236 u108 108),Z6099,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),Z6871,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4006 u96 96),Z7775,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4753 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1401,(R (R Z5312 u20 20) u126 126),Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R Z6366 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7103,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4903 u126 126),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5750 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2687 100),Z6588,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3574,Z7452,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2121,(R Z5975 u88 88),Z2121,Z2121⟩,⟨Z2896,Z6742,Z2896,Z2896⟩,⟨Z3759,Z7619,Z3759,Z3759⟩⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z5169 u78 78),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2317,Z6132,Z2317,Z2317⟩,⟨Z3086,(R Z6950 u88 88),Z3086,Z3086⟩,⟨(R (R (R Z4088 u12 12) u76 76) u102 102),Z7842,(R (R (R Z4088 u12 12) u76 76) u102 102),(R (R (R Z4088 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4227 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1180 u88 88),(R (R Z5213 u20 20) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2357,Z6242,Z2357,Z2357⟩,⟨(R u63 Z3125 63),Z6998,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4801 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1629 u30 30),Z5491,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2549 49),Z6426,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7143,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4929 u12 12) u20 20) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1931,(R (R Z5810 u102 102) u126 126),Z1931,Z1931⟩,⟨(R u113 Z2743 113),Z6627,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7525 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5049 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2150 44),Z6026,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2955 113),(R Z6804 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,Z7682,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4547 u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5259 u20 20) u96 96) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6286,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R Z3203 u30 30),Z7032,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4853 u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1736 u36 36),(R (R Z5656 u93 93) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2608 49),Z6534,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3455,Z7297,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4964 u12 12) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 Z2006 104),Z5838,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u86 Z2783 86),Z6693,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3677,(R Z7553 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z951,(R (R Z5070 u20 20) u78 78),Z951,Z951⟩,⟨Z2182,Z6066,Z2182,Z2182⟩,⟨(R u90 Z2995 90),Z6826,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3879,Z7756,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4739 u12 12) u76 76) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,(R (R Z5291 u20 20) u126 126),Z1366,Z1366⟩,⟨(R u104 Z2495 104),Z6334,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),(R Z7086 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6564,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3517,Z7415,Z3517,Z3517⟩⟩,⟨⟨Z682,(R (R (R (R Z5003 u12 12) u76 76) u96 96) u102 102),Z682,Z682⟩,⟨Z2095,(R Z5872 u126 126),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6719,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3727,Z7595,Z3727,Z3727⟩⟩,⟨⟨(R Z1020 u82 82),(R (R Z5145 u78 78) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2241,Z6112,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6881,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4038,Z7794,Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z173,(R Z4764 u78 78),Z173,Z173⟩,⟨Z1429,(R (R Z5443 u93 93) u96 96),Z1429,Z1429⟩,⟨(R u113 Z2532 113),(R Z6378 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z7110,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R (R Z4909 u12 12) u76 76) u78 78) u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1885,(R Z5790 u102 102),Z1885,Z1885⟩,⟨(R u100 Z2692 100),Z6595,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3582,(R Z7491 u88 88),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5028 u12 12) u76 76) u102 102) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2131,Z5991,Z2131,Z2131⟩,⟨(R Z2907 u88 88),Z6747,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3765,Z7629,Z3765,Z3765⟩⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5174 u78 78),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2327,Z6138,Z2327,Z2327⟩,⟨(R u44 Z3091 44),(R Z6956 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨(R (R Z4100 u12 12) u76 76),Z7852,(R (R Z4100 u12 12) u76 76),(R (R Z4100 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4120 u12 12) u76 76) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,(R (R Z5182 u78 78) u126 126),Z1141,Z1141⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨Z3108,Z6970,Z3108,Z3108⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4772 u20 20) u93 93),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1471 u30 30),(R (R Z5455 u96 96) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6391 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7117,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1897,(R Z5797 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7499 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5036 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z2137 44),Z6000,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2927 49),Z6785,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3797,Z7644,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5220 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨(R u63 Z3140 63),Z7006,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z244,Z4809,Z244,Z244⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5506,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6444,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,Z7151,Z3393,Z3393⟩⟩,⟨⟨Z466,(R (R (R Z4934 u12 12) u20 20) u76 76),Z466,Z466⟩,⟨Z1942,(R (R Z5816 u102 102) u126 126),Z1942,Z1942⟩,⟨Z2755,Z6662,Z2755,Z2755⟩,⟨Z3645,(R Z7531 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5054 u12 12) u76 76),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨Z2966,Z6810,Z2966,Z2966⟩,⟨Z3849,Z7733,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4618 u102 102) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1324 90),(R (R Z5265 u20 20) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6298,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),Z7058,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4872 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1763 u102 102),(R (R Z5678 u93 93) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),Z6540,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7331,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4987 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5846 u126 126),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2815 63),Z6699,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R Z7562 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z965,(R (R Z5093 u78 78) u102 102),Z965,Z965⟩,⟨(R Z2188 u108 108),Z6087,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3011 90),Z6844,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3886,Z7765,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4745 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1387,(R Z5305 u20 20),Z1387,Z1387⟩,⟨(R u49 Z2514 49),Z6347,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7093 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z359,Z4891,Z359,Z359⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5737 u96 96) u126 126),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2679 100),Z6571,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3542,Z7426,Z3542,Z3542⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5008 u12 12) u76 76) u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2108,Z5954,Z2108,Z2108⟩,⟨Z2877,Z6729,Z2877,Z2877⟩,⟨Z3735,Z7602,Z3735,Z3735⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5161 u78 78) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6118,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4064 u12 12) u76 76),Z7812,(R (R Z4064 u12 12) u76 76),(R (R Z4064 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u78 78) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z5188 u78 78),Z1154,Z1154⟩,⟨Z2347,Z6158,Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z6978,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4777 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5461 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨Z429,(R (R (R Z4919 u12 12) u76 76) u78 78),Z429,Z429⟩,⟨(R Z1918 u102 102),(R (R Z5801 u102 102) u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R Z7506 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5041 u12 12) u76 76) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2141,Z6015,Z2141,Z2141⟩,⟨Z2935,(R Z6794 u88 88),Z2935,Z2935⟩,⟨Z3813,Z7650,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4498 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z5247 u20 20) u93 93) u96 96),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2366,Z6270,Z2366,Z2366⟩,⟨Z3182,Z7012,Z3182,Z3182⟩⟩,⟨⟨Z256,Z4831,Z256,Z256⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5591 u93 93),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z6458,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3403,Z7162,Z3403,Z3403⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z4954 u12 12) u76 76) u93 93),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1946 u40 40),(R Z5822 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2767,Z6668,Z2767,Z2767⟩,⟨Z3661,(R Z7537 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z5060 u20 20) u78 78),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2169,(R Z6046 u88 88),Z2169,Z2169⟩,⟨Z2986,Z6816,Z2986,Z2986⟩,⟨Z3866,Z7740,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4710,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5278 u20 20) u102 102),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6311,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7070,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4876,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1787 u36 36),(R Z5689 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6555,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4991 u12 12) u76 76) u93 93) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5850,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2837 127),Z6706,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,(R Z7566 u88 88),Z3701,Z3701⟩⟩,⟨⟨Z1004,(R Z5100 u78 78),Z1004,Z1004⟩,⟨Z2229,Z6094,Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6853,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3982 u20 20),Z7772,(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4749 u12 12) u76 76),Z141,Z141⟩,⟨Z1392,(R (R Z5309 u20 20) u126 126),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z6361 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7098,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z370,(R Z4900 u126 126),Z370,Z370⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5747 u96 96),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2684,Z6580,Z2684,Z2684⟩,⟨Z3553,Z7445,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5021 u12 12) u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2113,Z5966,Z2113,Z2113⟩,⟨(R Z2884 u40 40),Z6735,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3746,Z7609,Z3746,Z3746⟩⟩,⟨⟨(R u86 Z1059 86),(R Z5165 u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6123,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u44 Z3079 44),(R Z6946 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩,⟨(R (R (R Z4080 u12 12) u76 76) u96 96),Z7839,(R (R (R Z4080 u12 12) u76 76) u96 96),(R (R (R Z4080 u12 12) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4186 u78 78) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1176 u88 88),(R Z5209 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨(R Z3122 u108 108),Z6993,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4782 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1624,(R Z5477 u102 102),Z1624,Z1624⟩,⟨(R u49 Z2546 49),Z6416,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4925 u12 12) u20 20) u76 76) u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1923,(R Z5807 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7511 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5045 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z2147 44),Z6019,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2947 113),(R Z6800 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,Z7665,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4522 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1265 90),(R (R Z5254 u20 20) u93 93),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2370,Z6279,Z2370,Z2370⟩,⟨(R Z3200 u30 30),Z7025,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4847 u93 93),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1733 u36 36),Z5635,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2597 49),Z6486,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7170,Z3420,Z3420⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4960 u12 12) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z2001 u40 40),Z5833,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2777 u22 22),Z6690,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3670,(R Z7543 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z948,(R (R Z5065 u20 20) u78 78),Z948,Z948⟩,⟨Z2179,Z6055,Z2179,Z2179⟩,⟨(R Z2990 u26 26),Z6821,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3875,Z7746,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4734 u12 12) u20 20) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,(R (R (R Z5284 u20 20) u102 102) u126 126),Z1344,Z1344⟩,⟨Z2454,Z6320,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7080,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4882 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u100 Z1796 100),(R (R Z5721 u96 96) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,Z6559,Z2658,Z2658⟩,⟨Z3498,(R Z7401 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4999 u12 12) u76 76) u93 93),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5858,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2847 127),Z6713,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3724,Z7589,Z3724,Z3724⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5139 u78 78) u96 96) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2237 u108 108),Z6106,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),Z6878,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4014 u102 102),Z7791,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4757 u78 78) u96 96),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5432 u96 96),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6367 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7104,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R (R Z4904 u12 12) u20 20) u76 76) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1871,(R (R Z5751 u96 96) u126 126),Z1871,Z1871⟩,⟨(R u100 Z2689 100),Z6590,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3575,Z7467,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2122,Z5978,Z2122,Z2122⟩,⟨(R u104 Z2897 104),Z6744,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3761,Z7620,Z3761,Z3761⟩⟩,⟨⟨(R u94 (R u86 Z1111 86) 94),(R Z5170 u78 78),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨(R u44 Z3087 44),(R Z6951 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨(R (R Z4092 u12 12) u76 76),Z7849,(R (R Z4092 u12 12) u76 76),(R (R Z4092 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1190,(R Z5214 u20 20),Z1190,Z1190⟩,⟨Z2358,Z6244,Z2358,Z2358⟩,⟨(R u63 Z3126 63),Z6999,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4802 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1630 u30 30),(R Z5493 u126 126),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6434,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3359,Z7144,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4930 u12 12) u20 20) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1932,(R Z5812 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R Z7527 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5050 u12 12) u76 76) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),Z6027,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2956 113),(R Z6805 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3837,Z7683,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4550 u96 96) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1317 90),(R (R Z5260 u20 20) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6290,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3232 63),Z7033,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4855 u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1737,(R (R Z5660 u93 93) u96 96),Z1737,Z1737⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R Z7310 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4965 u12 12) u76 76) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2007 104),Z5841,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u86 Z2792 86),Z6694,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3679,(R Z7554 u88 88),Z3679,Z3679⟩⟩,⟨⟨Z952,(R (R Z5071 u20 20) u78 78),Z952,Z952⟩,⟨(R Z2183 u108 108),Z6067,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3001 90),Z6827,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3880,Z7757,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4740 u12 12) u76 76) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1375,(R Z5294 u20 20),Z1375,Z1375⟩,⟨(R Z2503 u108 108),Z6336,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7087 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z349,Z4886,Z349,Z349⟩,⟨Z1817,(R Z5730 u96 96),Z1817,Z1817⟩,⟨(R (R Z2671 u20 20) u36 36),Z6566,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3519,Z7421,Z3519,Z3519⟩⟩,⟨⟨Z689,(R (R (R Z5004 u12 12) u76 76) u96 96),Z689,Z689⟩,⟨Z2096,Z5879,Z2096,Z2096⟩,⟨Z2855,Z6721,Z2855,Z2855⟩,⟨Z3729,Z7596,Z3729,Z3729⟩⟩,⟨⟨(R Z1021 u88 88),(R (R Z5146 u78 78) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2243 44),(R Z6114 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3056 127),Z6882,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4046 u126 126),Z7795,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4765 u78 78),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u90 Z1435 90),(R (R Z5445 u93 93) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2533 113),(R Z6386 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z7112,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R (R Z4910 u12 12) u76 76) u78 78) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1892,(R Z5791 u102 102),Z1892,Z1892⟩,⟨(R u100 Z2693 100),Z6598,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3585,(R Z7492 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5029 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨Z2912,Z6767,Z2912,Z2912⟩,⟨Z3767,Z7630,Z3767,Z3767⟩⟩,⟨⟨Z1129,(R Z5175 u78 78),Z1129,Z1129⟩,⟨Z2328,Z6139,Z2328,Z2328⟩,⟨Z3093,(R Z6957 u88 88),Z3093,Z3093⟩,(R (R Z4104 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29224 ok29224)
