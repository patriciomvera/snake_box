import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s37891 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 8117450188125295378468) (lf 57349)) (node (lf 167133284139057) (lf 1080977167783411736) (lf 167133284139057) (lf 167133284139057)) (node (lf 8929188018558074372242) (lf 1004400582834143244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 909835982755938374) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14027071629) (lf 3539313) (lf 8707746001783609655338) (lf 14027071629)) (node (lf 33539064487979) (lf 119858445107246) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1004423673115541524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018089) (lf 1062970471157170268) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 12885426211) (lf 7674728338052042227762) (lf 14698373275)) (node (lf 565315) (lf 136355548954736) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8560136003903971360780) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 1135020368882270286) (lf 7674755369545411149892) (lf 352291)) (node (lf 51132727140421) (lf 981902372551442508) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 936853737799548978) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 7453331363877431509012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 8560235096289913225252) (lf 4630683653)) (node (lf 12416606357) (lf 116558702215196) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509764628) (lf 936825694683004940) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315731) (lf 108859436556358) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 936849882931986480) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 828752497765449764) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 786499) (lf 7453367412465659838520) (lf 121508719763613)) (node (lf 1630279) (lf 9297996782744185028662) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 891817740988891178) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 8117504218126684389388) (lf 8657969217) (lf 8657969217))) (node (node (lf 10847144912193109418018) (lf 131952334995552) (lf 1062957271984472132) (lf 10847144912193109418018)) (node (lf 100949364644900102929432590) (lf 981897974907617358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792429645) (lf 1004411580903374904) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244337) (lf 8707800032884510294036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10403029131) (lf 3342685) (lf 7231952430489609371686) (lf 10403029131)) (node (lf 65424767508531) (lf 837755299040804892) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134471) (lf 122604942688268) (lf 14430134471) (lf 14430134471)) (node (lf 8121147507) (lf 111058459811914) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 1597464) (lf 1044942872669356080) (lf 1237015)) (node (lf 12685107357) (lf 136352327729216) (lf 12685107357) (lf 12685107357)) (node (lf 138553297944788) (lf 990896932388569124) (lf 138553297944788) (lf 138553297944788)) (node (lf 114852675792889672121417788) (lf 8560027917512914272268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 107214061436974) (lf 8117504242315940200504) (lf 778267)) (node (lf 7047094343) (lf 1080963973644025910) (lf 7047094343) (lf 7047094343)) (node (lf 7986798631) (lf 105015708942384) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 6936714443421567451156) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 12214255640) (lf 8707854105766852788298) (lf 1400875)) (node (lf 62127843434573) (lf 1135039055815114848) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 936852082962071612) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 6789167521225479897124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10537246859) (lf 3211625) (lf 1062940779310055462) (lf 10537246859)) (node (lf 35737953558553) (lf 8043744272225569259548) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 882786897200971796) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 122609506091088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261038683667218452) (lf 13087506460) (lf 1044949469739221040) (lf 1261038683667218452)) (node (lf 1564847) (lf 119860995244116) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 860288695038050342) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 945832893065068556) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1116999922454822970) (lf 7674737350748855124028) (lf 1826967)) (node (lf 129206509461643) (lf 8855365002464456196160) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121098345) (lf 120952655151152) (lf 8121098345) (lf 8121098345)) (node (lf 3375389) (lf 1044916484390125588) (lf 3375389) (lf 3375389))) (node (node (lf 26941189316623) (lf 1080963973643681816) (lf 8707908153360427843666) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 860268902083624972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695729) (lf 945863686705791044) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162439) (lf 6936804524210208047140) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7674737337554715590692) (lf 155659)) (node (lf 11289920815357025861650) (lf 1135023662652096536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995625029) (lf 846753702135431180) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731804368) (lf 945864786217418822) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 3277173) (lf 8707800044979138199594) (lf 3422724115)) (node (lf 67624059232299) (lf 138550143057966) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 1062954525352886292) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 120954064461916) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 1335372) (lf 8707746006181656166450) (lf 51129237069845)) (node (lf 1614019) (lf 819750794793762862) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 105014501474342) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 7674728317161321299980) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 981902379597906006) (lf 909834884653596740) (lf 1400995)) (node (lf 51132727140365) (lf 1080983764853276748) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 1004423675128807474) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 8707709960891962720276) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 8707854084876131860516) (lf 2617434119)) (node (lf 12685090981) (lf 131951865233436) (lf 12685090981) (lf 12685090981)) (node (lf 121510330785989) (lf 1004418175020449804) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867123) (lf 945866985240674378) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496389) (lf 3539325) (lf 882808885621522480) (lf 15944596496389)) (node (lf 9224227824150620029098) (lf 117660227125306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1004410480049553444) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 16107044931) (lf 8560172056890246201400) (lf 121508719730829)) (node (lf 5839052807) (lf 8855301946572114755638) (lf 5839052807) (lf 5839052807)) (node (lf 15906709733) (lf 936842187357421610) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 8117513225325939146764) (lf 17249050817) (lf 17249050817))) (node (node (lf 15503581351) (lf 138551552344160) (lf 936857581929496646) (lf 15503581351)) (node (lf 131405666967751) (lf 963886874932985940) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 945860937456959544) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227955) (lf 8707809040083765051412) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624270987) (lf 3440993) (lf 7453367402570055188518) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 927827290380402716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 1004393986301149204) (lf 14430036119) (lf 14430036119)) (node (lf 7986896983) (lf 1004418179583852624) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 107215269134360) (lf 945864778902454320) (lf 5838675991)) (node (lf 16980123837) (lf 14362001484) (lf 16980123837) (lf 16980123837)) (node (lf 138553297895580) (lf 1044940127917113380) (lf 138553297895580) (lf 138553297895580)) (node (lf 139105067180221) (lf 7231871351402665394188) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 8117513249515194957880) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1135009369000869946) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 122608700391472) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 738671710534139924) (lf 3244301) (lf 3244301))) (node (node (lf 10994736881380117200906) (lf 13825064984) (lf 8117513262709334491216) (lf 10994736881380117200906)) (node (lf 6510223437) (lf 105014501302310) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 1044940129527726140) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 828752495148138532) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5301985295) (lf 3178861) (lf 1044928579018031146) (lf 5301985295)) (node (lf 1405189058732695606) (lf 9298140883638609985564) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 104575551798932480008470554) (lf 1004411578487455764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393785) (lf 1044950575089516626) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 1062964968028782640) (lf 1946378259)) (node (lf 70922862567473) (lf 138552693194836) (lf 70922862567473) (lf 70922862567473)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 76973598965772) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 113262784528460) (lf 7748569363040101335100) (lf 1318945)) (node (lf 1053962173196812426) (lf 1116998268757999680) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016103) (lf 129755190755376) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 8117369114535909539860) (lf 3522845) (lf 3522845))) (node (node (lf 91277957943850287122169894) (lf 105559559241752) (lf 1044956067614490716) (lf 91277957943850287122169894)) (node (lf 120410953392339) (lf 738667311078342668) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129454063665) (lf 990899676537126980) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342663) (lf 7674674287159932289060) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3293521) (lf 8560199067492894195748) (lf 1597579)) (node (lf 12550824083) (lf 136347495694360) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 1004410478438940684) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 1004423676470984774) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3342711) (lf 1062942978333311018) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 113261912113206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 81371645861908) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1062977070374420584) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 14228414548) (lf 7748569357542543196210) (lf 51131384569869)) (node (lf 1613893) (lf 9297978763947629002798) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 122606955397162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 882782500563746828) (lf 8658067577) (lf 8658067577))) (node (node (lf 160535408844834) (lf 1117010368419266646) (lf 936856482417868868) (lf 160535408844834)) (node (lf 59928551661581) (lf 136347495694412) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 105015306780722) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 8117450179329202356244) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006739467) (lf 3440987) (lf 6936741474914936373286) (lf 1006739467)) (node (lf 846777896962130068) (lf 9297942725255005323292) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14832803989) (lf 1044940126306500620) (lf 14832803989) (lf 14832803989)) (node (lf 68727329300565) (lf 990902975072010314) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 990895278289027120) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983244) (lf 909832139095752740) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727731888189) (lf 666609718449569804) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939724) (lf 16912769148) (lf 7748524324844804292664) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 1080963973643862070) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 1004423674591936554) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 8560280119092047478796) (lf 3162371) (lf 3162371))) (node (node (lf 15637733541) (lf 864776894657298456) (lf 1062958371496099910) (lf 15637733541)) (node (lf 8781650092566125297862) (lf 981902372954128470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 1062954527768805432) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 990873289667346452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7674755353052736733222) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 85768350040092) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 81370236190740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 1044949475577888848) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642899) (lf 117658683621400) (lf 108859436351536) (lf 14429642899)) (node (lf 1564735) (lf 16643981388) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1062954526426628132) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 7231889365801174908940) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564833) (lf 963877534855512118) (lf 990893080876646456) (lf 1564833)) (node (lf 50032947060747) (lf 981886979791339578) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781959) (lf 111063492804656) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 765693308298412052) (lf 3277077) (lf 3277077))) (node (node (lf 837765199679471754) (lf 786456) (lf 8707854109065387671632) (lf 837765199679471754)) (node (lf 12396716473473078771788) (lf 107764958093380) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 945846087204601892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11745222795) (lf 3342701) (lf 8117369126630537445418) (lf 11745222795)) (node (lf 12953526455) (lf 9298239962830412316700) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 936853735786283028) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 1062964968028889170) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 120954064437296) (lf 10537361555)) (node (lf 96718788228421268288176160) (lf 138552827412566) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 942187) (lf 909832139229970470) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 7453313345080875483148) (lf 2105595) (lf 2105595))) (node (node (lf 4362346521) (lf 131952334995532) (lf 936852084371357756) (lf 4362346521)) (node (lf 59928820162635) (lf 981897974504865868) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081641) (lf 860290894866645042) (lf 16712081641) (lf 16712081641)) (node (lf 3473695) (lf 7674674278363839266836) (lf 3473695) (lf 3473695))) (node (node (lf 855780147877691534) (lf 116553870311448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 1004393985764278284) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991998988336) (lf 1044957722250641476) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162443) (lf 7674692301558441803812) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1409392645) (lf 3277139) (lf 8117504231320823922724) (lf 1409392645)) (node (lf 133603213598867) (lf 102265050841116) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 909832137485139980) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 1062958376529264710) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3473785) (lf 936846584397054000) (lf 14161207443)) (node (lf 103916399648939) (lf 12214599734) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 1004396186398179364) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 129750157590591) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 14631067738) (lf 8560280139982768406578) (lf 121506572230805)) (node (lf 14228693186) (lf 95663954690094) (lf 14228693186) (lf 14228693186)) (node (lf 7047258181) (lf 1004406082405629994) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 8560199054298754662412) (lf 8658034801) (lf 8658034801))) (node (node (lf 1876133) (lf 1080983770423492698) (lf 8707854102468317904964) (lf 1876133)) (node (lf 44535523139655) (lf 1135043453861691468) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 882810542673657912) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 8117477200926966628372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885804043) (lf 3195229) (lf 936839987327270950) (lf 2885804043)) (node (lf 103366039732372) (lf 819740900531290140) (lf 103366039732372) (lf 103366039732372)) (node (lf 1761367) (lf 1062926485121916940) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 1062960575552520266) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108525670547) (lf 107212852920344) (lf 909834881834975280) (lf 117108525670547)) (node (lf 68723839311901) (lf 117660629778496) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 936838888822538276) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366077) (lf 7453223273088327909388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 107214061273134) (lf 7674755362948341383224) (lf 270351)) (node (lf 126458200121538) (lf 954863183003811894) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449944167) (lf 105014769909802) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 1044912087149379596) (lf 3260675) (lf 3260675))) (node (node (lf 15637880997) (lf 85768349646872) (lf 936859780952752202) (lf 15637880997)) (node (lf 8781650092016033906830) (lf 1117012562409160794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554371817700) (lf 882810542942093372) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178809) (lf 6789149506826970382372) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1207006482449645572) (lf 3260771) (lf 8707800042780114944038) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 927827291588378652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644751572) (lf 860288693830090772) (lf 16644751572) (lf 16644751572)) (node (lf 16712130743) (lf 1062963868517261392) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338296188949) (lf 136352529055768) (lf 1062960569982206000) (lf 31338296188949)) (node (lf 516143) (lf 131955220676686) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 122606553301028) (lf 1827023) (lf 1827023)) (node (lf 1153060609606779068) (lf 882782497342357516) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564827) (lf 1116999922186387510) (lf 7453367414664683094076) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 981890277923455040) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908841) (lf 115461539381296) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 909808493555744788) (lf 3424537) (lf 3424537))) (node (node (lf 8633913991695749628042) (lf 819750793317302296) (lf 1062963869054238800) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 127558314950719) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 1004413780731969604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 90167738499108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 14026924173) (lf 3441009) (lf 828755797709619242) (lf 14026924173)) (node (lf 16711688377) (lf 11677564974) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 945837291984273428) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 122609640308818) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627475) (lf 12215148598) (lf 7231952437086679138354) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 138553095848026) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 945847187588923430) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 8707691942095406694412) (lf 2105535) (lf 2105535))) (node (node (lf 12953329821) (lf 113260637192270) (lf 990895279899902012) (lf 12953329821)) (node (lf 42336231399437) (lf 981901273039798348) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 891817741525762098) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 8707691946493453205524) (lf 3195173) (lf 3195173))) (node (node (lf 62126769446959) (lf 131948912148504) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605092909203) (lf 105012756086796) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107217) (lf 107764958265412) (lf 132507192107217) (lf 132507192107217)) (node (lf 3293515) (lf 846766897684250660) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 8560172045895129923620) (lf 90117)) (node (lf 1466419) (lf 981901273039798296) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 860288693293219852) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 1004413780866187334) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1712289) (lf 3178869) (lf 7674737340853250474026) (lf 1712289)) (node (lf 33539064487963) (lf 11677728814) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 1044940126843371540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 1062970465587028060) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 12886237248) (lf 7748515314347014651954) (lf 1286173)) (node (lf 581699) (lf 138554572243056) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1044940128051331110) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8707709956493916209164) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 116559172075604) (lf 8117477227315245695044) (lf 417827)) (node (lf 59928820162629) (lf 117654187327564) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 936846585403932722) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 7674692292762348781588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 8707809048879858073636) (lf 4630814725)) (node (lf 12685041829) (lf 117658213859356) (lf 12685041829) (lf 12685041829)) (node (lf 14832804051) (lf 1004417075508805644) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 122608835002438) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 3375485) (lf 990893079265738800) (lf 1220629)) (node (lf 138001260109995) (lf 12482871354) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 860290893927120932) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 6789068428839538032652) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 1597536) (lf 7674728341350577111096) (lf 103914386137229)) (node (lf 5839118407) (lf 864791189114060854) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 8560226075896518934540) (lf 8657838145) (lf 8657838145))) (node (node (lf 10847144907794593103878) (lf 131954482479200) (lf 8117504250012521594950) (lf 10847144907794593103878)) (node (lf 114912858300615) (lf 1080977167783559246) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408036) (lf 909832140437930040) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 936830094138802196) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 7305739406784581795878) (lf 11476770955)) (node (lf 65424767508519) (lf 864776895462899740) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650899) (lf 860277698713649172) (lf 16577650899) (lf 16577650899)) (node (lf 8121147495) (lf 122609103437898) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 107214061027352) (lf 1062957271447273520) (lf 1677910035)) (node (lf 16980091067) (lf 138551351017536) (lf 16980091067) (lf 16980091067)) (node (lf 121510666338460) (lf 990882084351082532) (lf 121510666338460) (lf 121510666338460)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 1080971124630487086) (lf 8560226100085774745656) (lf 188431)) (node (lf 7047094341) (lf 7822284280641524072506) (lf 7047094341) (lf 7047094341)) (node (lf 6912794663) (lf 105015977410608) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 32438747488267) (lf 12482723864) (lf 990902976481296458) (lf 32438747488267)) (node (lf 6510223439) (lf 105012756471820) (lf 6510223439) (lf 6510223439)) (node (lf 7449927727) (lf 945860937725395004) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 7674611236765148987428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10470137994) (lf 3260777) (lf 828755793683021866) (lf 10470137994)) (node (lf 66524816023607) (lf 963856088607408156) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 990907379560972370) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038684137005078) (lf 878301993364799516) (lf 1062963868517138480) (lf 1261038684137005078)) (node (lf 1581121) (lf 14227865684) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 1004403883113906214) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056887) (lf 990868890009862156) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 105564055633984) (lf 8560181066288524214332) (lf 1564815)) (node (lf 1053962173398212802) (lf 9150539929242110165056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 122610311200816) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 1062930883168043028) (lf 3391773) (lf 3391773))) (node (node (lf 25841409253391) (lf 864793387331960856) (lf 1044950570056351826) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 666609717040283660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186161) (lf 945863680263340100) (lf 70926084186161) (lf 70926084186161)) (node (lf 3211591) (lf 7231952429390097743908) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 12550856883) (lf 119853210615832) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045651) (lf 1004406080392364044) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011597586640) (lf 945864779774967878) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570207763) (lf 3309941) (lf 936842188766707754) (lf 5570207763)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 1062930883168428052) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615731) (lf 122610311397468) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 1597516) (lf 882803391284674610) (lf 33537050976269)) (node (lf 1630403) (lf 7600878309163263246382) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 91267250511910) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 117658683703382) (lf 8117504248913009967172) (lf 1466531)) (node (lf 59928820162573) (lf 1117012562409111628) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1044940128856637490) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 846758101591228436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 8707908128071660404772) (lf 4764917767)) (node (lf 12685090965) (lf 136349911810076) (lf 12685090965) (lf 12685090965)) (node (lf 121510330785941) (lf 990896930777956364) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329415253) (lf 945866978798223434) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190542357) (lf 3359103) (lf 891816085010481200) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 12483035194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51132995575837) (lf 891817740586237988) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 8117234002149041668108) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 16107724912) (lf 8707746009480191049784) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 9298023804341949300790) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 945860936517435434) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 8560235083095773691916) (lf 17249018097) (lf 17249018097))) (node (node (lf 15503646887) (lf 1117024662070427760) (lf 8560280150977884684358) (lf 15503646887)) (node (lf 131405532717255) (lf 981901273442500692) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 990896933730746424) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277107) (lf 945837293393559572) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476885643) (lf 3473761) (lf 7674728331454972461094) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 954848888547278876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650839) (lf 860280997248581652) (lf 16577650839) (lf 16577650839)) (node (lf 7986896951) (lf 990906280049344592) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 10939367448) (lf 990900775847247920) (lf 5838659603)) (node (lf 139101174472861) (lf 14630469708) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 1044925280483532836) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 7674593209172499939340) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319067) (lf 100066497495094) (lf 945857084602859576) (lf 1319067)) (node (lf 50033081294923) (lf 927843784262795322) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 108864469516336) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 747678909788897300) (lf 3293453) (lf 3293453))) (node (node (lf 102816082649227) (lf 14227767320) (lf 8560235120479169036368) (lf 102816082649227)) (node (lf 7583965261) (lf 105014769737770) (lf 7583965261) (lf 7583965261)) (node (lf 16175194319) (lf 1062954528037240892) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 882795691481890852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171595) (lf 3244397) (lf 1062942977795948586) (lf 1171595)) (node (lf 12953526455) (lf 1080949679992864796) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 909832138022010900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 1044950569250971730) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 115456506216496) (lf 3959660571)) (node (lf 35737953509409) (lf 14362083414) (lf 35737953509409) (lf 35737953509409)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 974959) (lf 7231925394598193938444) (lf 974959) (lf 974959))) (node (node (lf 2214830105) (lf 119859854393420) (lf 8117504244514963456060) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 1135012667535917120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 12818743344) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 801722105317441556) (lf 3359007) (lf 3359007))) (node (node (lf 91277957943849737030778894) (lf 1080969471201902616) (lf 1062970466124005468) (lf 91277957943849737030778894)) (node (lf 133605092925651) (lf 1004392886252634124) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 1004423676336767044) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3375433) (lf 8560118002699601379364) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335443) (lf 3162451) (lf 8707773020082839044132) (lf 1335443)) (node (lf 16308986035) (lf 138546787385368) (lf 16308986035) (lf 16308986035)) (node (lf 64327135158293) (lf 891817738975625228) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 1044943978019749958) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3375481) (lf 846774590507466800) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 122605479559188) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255266875) (lf 127556167565416) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 8117504239017405317170) (lf 85837127663781805736280084)) (node (lf 5704884293) (lf 9297996778346138517550) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 860285396771553322) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 7674755338759085572108) (lf 8658067569) (lf 8658067569))) (node (node (lf 1315106069256880132) (lf 119853210615843) (lf 8117513256112264724548) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 138546787385420) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 97864320278578) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 882786898610257940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812045835) (lf 3490139) (lf 846767993437683750) (lf 1812045835)) (node (lf 103366442500260) (lf 7084369465202851627036) (lf 103366442500260) (lf 103366442500260)) (node (lf 14295802005) (lf 1044912086343999500) (lf 14295802005) (lf 14295802005)) (node (lf 112434676557187077582389332) (lf 1004423676739420234) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 1044938474622779440) (lf 10182981044251920580612)) (node (lf 35738222026781) (lf 12885524544) (lf 35738222026781) (lf 35738222026781)) (node (lf 105180088500219139439820828) (lf 909817291058266148) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889558125) (lf 738667307924226060) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414155484147122316) (lf 16913031292) (lf 8117459206319666413624) (lf 8117414155484147122316)) (node (lf 1035945575865442498) (lf 1116992771199696950) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15369543845) (lf 1044940128319766570) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 8707854071681992327180) (lf 3187075) (lf 3187075))) (node (node (lf 1515687) (lf 85767007469592) (lf 8117504252211544850506) (lf 1515687)) (node (lf 8191291231262545068174) (lf 1080981565830070358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 105015709433912) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 8707908119275567382548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155085) (lf 3162467) (lf 8707773021182350671910) (lf 1155085)) (node (lf 100617327796375) (lf 1080949679992700956) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868629) (lf 122605479002132) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 1044949469739343952) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 117660831105048) (lf 936859778536783920) (lf 14429905047)) (node (lf 532543) (lf 16912449612) (lf 532543) (lf 532543)) (node (lf 778319) (lf 1062939679261450276) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 8117333081340843999244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826977) (lf 981891933365026870) (lf 8707908139066776682552) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 8855419042361449857082) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 114354578513968) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 828743699055116308) (lf 3293461) (lf 3293461))) (node (node (lf 1053944579064422562) (lf 16107044888) (lf 990906275016179792) (lf 1053944579064422562)) (node (lf 16174948559) (lf 115461539487826) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 990882084149395492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13892706443) (lf 3285391) (lf 7231952432688632627242) (lf 13892706443)) (node (lf 136902151184567) (lf 100067235512366) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139091) (lf 936830092729516052) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 1062972121699680338) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 1135014318951071772) (lf 1062977062656868400) (lf 10537361547)) (node (lf 96718788228421268019740704) (lf 14630518874) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106994141370981130044981282) (lf 1004413778718703654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 7674674273965792755724) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 136350381572172) (lf 8117513251714218213436) (lf 6509830169)) (node (lf 44535388921869) (lf 113256140750924) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465828) (lf 882810542271004722) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 7748461254658811691028) (lf 3490079) (lf 3490079))) (node (node (lf 1071961176664260774) (lf 117653516156952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 860280996711710732) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991730552880) (lf 1062957277017636932) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195211) (lf 8117414159328276348964) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 2483134469) (lf 3293523) (lf 8560226089090658467876) (lf 2483134469)) (node (lf 8929061901273685835922) (lf 105563585773596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 909804096918732812) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 1062958370959122502) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 3506553) (lf 882806686598234160) (lf 12013756563)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 105014366699556) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 129755190820972) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 14631329882) (lf 990889782341763122) (lf 103914386186381)) (node (lf 15302435010) (lf 9150539919346505515054) (lf 15302435010) (lf 15302435010)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 8707773006888699510796) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368103) (lf 1117012567442522202) (lf 990899677946413124) (lf 1368103)) (node (lf 61028331806791) (lf 954876377143345230) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478797) (lf 882806688410271800) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522863) (lf 909808496374530068) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033385995) (lf 3244381) (lf 990883183661023270) (lf 5033385995)) (node (lf 103366442385556) (lf 9297978754052024352796) (lf 103366442385556) (lf 103366442385556)) (node (lf 12617996332616565440534) (lf 1062972117002059788) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724936101522781798484) (lf 1062960569982378058) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 286744) (lf 936856480001851440) (lf 14295408787)) (node (lf 1423172670715281436) (lf 119859653066816) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 121510733455517) (lf 1004417077119418404) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329235005) (lf 7674584201973245181964) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 927848737299611694) (lf 8117477220718175928376) (lf 778273)) (node (lf 1035945575865442498) (lf 9150539923744552026166) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 93466273767466) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 1062926485658894348) (lf 3285391) (lf 3285391))) (node (node (lf 1908901) (lf 1080949679992307736) (lf 8117513259410799607882) (lf 1908901)) (node (lf 1712209) (lf 1135026961187078234) (lf 1712209) (lf 1712209)) (node (lf 138554573168868) (lf 882808887433527356) (lf 138554573168868) (lf 138554573168868)) (node (lf 3359035) (lf 7674593222366639472676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1207006483456303114) (lf 3309923) (lf 936839989743452198) (lf 1207006483456303114)) (node (lf 9076653869361651826838) (lf 8043735265026314502172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644751572) (lf 1004403881905946644) (lf 16644751572) (lf 16644751572)) (node (lf 16577880279) (lf 1062972121565462608) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598996) (lf 10469269532) (lf 111058459639856) (lf 10330428900450345598996)) (node (lf 1581247) (lf 136353267253326) (lf 1581247) (lf 1581247)) (node (lf 70925010313297) (lf 860280998456541222) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513899808129212) (lf 891789696731316236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 7674728343549600366652) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 105559559340096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161895) (lf 115455096930352) (lf 7584161895) (lf 7584161895)) (node (lf 3473689) (lf 936830091722620948) (lf 3473689) (lf 3473689))) (node (node (lf 1433647) (lf 864786790262095896) (lf 8560280157574954451026) (lf 1433647)) (node (lf 63228026216531) (lf 127556167467103) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 936856487451033668) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 7231925407792333471780) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1712271) (lf 3457393) (lf 7453331375972059414570) (lf 1712271)) (node (lf 2039993) (lf 113261375242286) (lf 2039993) (lf 2039993)) (node (lf 138003407855819) (lf 1004418175557320724) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130793) (lf 1044956072647655516) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111123) (lf 13087719478) (lf 7231970451485188653106) (lf 14698111123)) (node (lf 1153027620231151776) (lf 16107044960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 828739305035202572) (lf 2056439) (lf 2056439))) (node (node (lf 1581217) (lf 113262784675918) (lf 8707908141265799938108) (lf 1581217)) (node (lf 59929625469003) (lf 116554675683404) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 1004411580500721714) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 828743703081713684) (lf 3227941) (lf 3227941))) (node (node (lf 167130062790702) (lf 138546787221528) (lf 167130062790702) (lf 167130062790702)) (node (lf 133605361344659) (lf 76972189679628) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192074449) (lf 107759924928580) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 8707745998485074772004) (lf 90119)) (node (lf 32439284424723) (lf 116554675683352) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 1004403881369075724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1085498367919587536) (lf 936857580520210502) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114359947870348) (lf 3195253) (lf 8117504234619358806058) (lf 114359947870348)) (node (lf 67624059232307) (lf 131953073193006) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029609626) (lf 1044916484390510612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 1062972122370768988) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944730714125) (lf 12885450816) (lf 8117450195821876772914) (lf 15944730714125)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1062954526560845862) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 846753703544717324) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 116561319559252) (lf 8560199085085080240196) (lf 1351843)) (node (lf 44535388872717) (lf 1080981565829988428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 945860937054306354) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 945846089486581796) (lf 2617368583)) (node (lf 12685041813) (lf 119857237147676) (lf 12685041813) (lf 12685041813)) (node (lf 14295916741) (lf 945860934504169484) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 936859779543466058) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 3391869) (lf 1044936275599491120) (lf 15944596496403)) (node (lf 138001260044443) (lf 113262180548666) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057741) (lf 882810541331480612) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 6936642381429482881036) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 16107044899) (lf 7748515317645549535288) (lf 121506572181645)) (node (lf 6912860231) (lf 7822284278442500816950) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 909832139498405930) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 8707800028486463782924) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144912192639614982) (lf 136350381572192) (lf 8560226107782356140102) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 1117005965339394126) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 936853738202202168) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162419) (lf 8117513229723985657876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 30239992635415) (lf 864776896805077020) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 738671709124853780) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 945870283775557712) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 107214597963800) (lf 107759924707376) (lf 1677910023)) (node (lf 139100906021021) (lf 13825065036) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 1004423674189283364) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 738667312487628812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516119) (lf 1116999921649516590) (lf 8707800052675719594040) (lf 516119)) (node (lf 180326886932550) (lf 864793389479493690) (lf 180326886932550) (lf 180326886932550)) (node (lf 16040927463) (lf 107764957872176) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 8560027921910960783380) (lf 3383707) (lf 3383707))) (node (node (lf 58827831894059) (lf 12885426200) (lf 8707908148962381332554) (lf 58827831894059)) (node (lf 7583965263) (lf 105013293342740) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 990896933999181884) (lf 7449731119) (lf 7449731119)) (node (lf 3277117) (lf 8560054952304818077732) (lf 3277117) (lf 3277117)))) (node (node (node (lf 5301723147) (lf 3309929) (lf 846770192460939306) (lf 5301723147)) (node (lf 66524279136281) (lf 981870487116922908) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 891817739512496148) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 1261038684137005076) (lf 878304192388087836) (lf 114356994572336) (lf 1261038684137005076)) (node (lf 35738222010417) (lf 131955623329876) (lf 35738222010417) (lf 35738222010417)) (node (lf 12987084341976450596896) (lf 860290894061338662) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056879) (lf 1044912086343614476) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 7674755365147364638780) (lf 1826959)) (node (lf 981897982089117834) (lf 9298113881832055013440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803303) (lf 127556167467056) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 81371645476884) (lf 3440925) (lf 3440925))) (node (node (lf 61026049810471) (lf 105558217064472) (lf 1062964968565866578) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 1004384090159480844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722499121) (lf 1004418178778546244) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260743) (lf 7305739405685070168100) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 8707755005684329529380) (lf 1204363)) (node (lf 12282388627) (lf 1135026961187029016) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 882810539720867852) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3342709) (lf 8707854088174666743850) (lf 5570453523)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817037) (lf 1062972117538930708) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615723) (lf 1062977068226936936) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237020685) (lf 13825761358) (lf 8117459203021131530290) (lf 51129237020685)) (node (lf 1663171) (lf 819750796135940142) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 122606687518758) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 8560172032700990390284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351717) (lf 117660831187030) (lf 8560226106682844512324) (lf 1351717)) (node (lf 59929625468997) (lf 1135026961187029068) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 1044957721042681906) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 7674728321559367811092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 1044925281288912932) (lf 4765048839)) (node (lf 12416491669) (lf 138548935098396) (lf 12416491669) (lf 12416491669)) (node (lf 117112149942421) (lf 990868890211549196) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 1004418179181199434) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46730922074117) (lf 3383707) (lf 909830483788398640) (lf 46730922074117)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 891802892548751396) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 8559955859918876213260) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117288054694580748428) (lf 16644333688) (lf 882806689819557944) (lf 8117288054694580748428)) (node (lf 56630687883271) (lf 963870381587398710) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241445) (lf 1004418177033715754) (lf 15638241445) (lf 15638241445)) (node (lf 17249018049) (lf 8707809035685718540300) (lf 17249018049) (lf 17249018049))) (node (node (lf 1035927981531652258) (lf 1135039060579942512) (lf 8707854103567829532742) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1080980466318442580) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 1044940129259290680) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 8560280123490093989908) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 8707745999584586399782) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 963856087936237596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1004396185324437524) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 990906273606893648) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 13086851096) (lf 1044943972181000240) (lf 5838921751)) (node (lf 16980091037) (lf 786508) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 1044957720103157796) (lf 794719) (lf 794719)) (node (lf 141304224653533) (lf 8117315066942334484492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319063) (lf 107214598144054) (lf 8560280143281303289912) (lf 1319063)) (node (lf 58829174317131) (lf 954865382027067450) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911047) (lf 108858027065392) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 6789167512429386874900) (lf 3326221) (lf 3326221))) (node (node (lf 129204361715851) (lf 14362001432) (lf 8707809073069113884752) (lf 129204361715851)) (node (lf 62128917192781) (lf 105015306608690) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 105015977869372) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 909817289648767012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1433743) (lf 3260781) (lf 6936777505910978658346) (lf 1433743)) (node (lf 1515703) (lf 1134992876326617116) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122617) (lf 1044957723190165586) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107144219) (lf 107212853477404) (lf 1044956066809086000) (lf 6107144219)) (node (lf 96716463925156082222497824) (lf 131955757547606) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 891817740720455718) (lf 876647) (lf 876647)) (node (lf 974943) (lf 7231952416195958210572) (lf 974943) (lf 974943))) (node (node (lf 4362346525) (lf 10939531340) (lf 8560226102284798001212) (lf 4362346525)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145189) (lf 7785406512) (lf 16175145189) (lf 16175145189)) (node (lf 3408159) (lf 7231952420594004721684) (lf 3408159) (lf 3408159))) (node (node (lf 131403384971431) (lf 1116998268757737496) (lf 1062977063193772136) (lf 131403384971431)) (node (lf 118211795902611) (lf 860278797688422412) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184944) (lf 1044942878508122180) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3424585) (lf 8707691955289546227748) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597587) (lf 3195219) (lf 909817292467552292) (lf 1597587)) (node (lf 16308920467) (lf 95667980976156) (lf 16308920467) (lf 16308920467)) (node (lf 64327672045637) (lf 891789698409218060) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896979) (lf 1044943972181205062) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161191059) (lf 3424633) (lf 882803388063301680) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 117659958689846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 860278799299035172) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 127551134302303) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 14362632278) (lf 8707800049377184710706) (lf 85837127663781805736280076)) (node (lf 5704818693) (lf 7600923345159537033262) (lf 5704818693) (lf 5704818693)) (node (lf 7315726437) (lf 860288695306485802) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 7748542315054057996300) (lf 8658067553) (lf 8658067553))) (node (node (lf 1315106069256880132) (lf 119857706958938) (lf 945863681672626244) (lf 1315106069256880132)) (node (lf 100344827939109294114947140) (lf 1117024657037197388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 122607492825138) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 891794097865015316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3539291) (lf 882796790993518630) (lf 2885787659)) (node (lf 103366442500244) (lf 819740899189112860) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510330671253) (lf 1044957718492545036) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681444) (lf 1044946171204460618) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046450943836164) (lf 107214597963811) (lf 1062952873400696880) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 113262583201856) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726917660) (lf 1004413778584485924) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889558077) (lf 6789140486433576091660) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117414157133615890572) (lf 819750800632234030) (lf 8560181064089500958776) (lf 8117414157133615890572)) (node (lf 117661570228418) (lf 927841585239539766) (lf 117661570228418) (lf 117661570228418)) (node (lf 1062977070777794724) (lf 1062954526829281322) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3195139) (lf 990868891620835340) (lf 3195139) (lf 3195139))) (node (node (lf 1908903) (lf 954848888546885656) (lf 8560226109981379395658) (lf 1908903)) (node (lf 8781650092566125297806) (lf 1135024762163822678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302051044) (lf 101162855161912) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506487) (lf 1044916485195890708) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42333143932933) (lf 3195235) (lf 7748569350945473429542) (lf 42333143932933)) (node (lf 7010591510958326464662) (lf 1134992876326453276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644751572) (lf 860285395295158292) (lf 16644751572) (lf 16644751572)) (node (lf 16712130791) (lf 1044957723055947856) (lf 16712130791) (lf 16712130791))) (node (node (lf 117659959222418) (lf 119859854393368) (lf 945866977925742640) (lf 117659959222418)) (node (lf 516155) (lf 116562057658446) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 105014367256612) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 828739301008605196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 107214598307894) (lf 1062950674914705464) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1080966172667281466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 114362027737136) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 846758097833033748) (lf 3326229) (lf 3326229))) (node (node (lf 1053937981793255562) (lf 16643981336) (lf 8707908152260916215888) (lf 1053937981793255562)) (node (lf 16107839694) (lf 122610311200831) (lf 16107839694) (lf 16107839694)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 1044925280483147812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13892968591) (lf 3375473) (lf 7674674290458467172394) (lf 13892968591)) (node (lf 16711622839) (lf 102266258800686) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 1004417076045676564) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 115461539659858) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550643867) (lf 11678277678) (lf 127551134302256) (lf 12550643867)) (node (lf 869299194305118368) (lf 131956025983066) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 936853736994242598) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 8117396131735627300876) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 136352529055820) (lf 8560280145480326545468) (lf 6510092321)) (node (lf 51132458688581) (lf 1080977167783411788) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 882803389875388466) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 8117396136133673811988) (lf 3522847) (lf 3522847))) (node (node (lf 1071961176664260750) (lf 119852807847960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 765688908842614796) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279994892218925104) (lf 1062957271447494724) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3244363) (lf 8560136017098110894116) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 4630618117) (lf 3342675) (lf 8707800041680603316260) (lf 4630618117)) (node (lf 12685090995) (lf 10469605404) (lf 12685090995) (lf 12685090995)) (node (lf 12544200348022960848916) (lf 1004413776973873164) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 1062972120894373958) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3539321) (lf 891813885987192880) (lf 14161240211)) (node (lf 103916399583387) (lf 136351656640566) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 860285396368900132) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 129750157590623) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 786467) (lf 7231970454783723536440) (lf 121506840682645)) (node (lf 125358554259650) (lf 9298113871936450363438) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 909804098328018956) (lf 8658034753) (lf 8658034753))) (node (node (lf 30239724199943) (lf 1135026965952036954) (lf 8707908145663846449220) (lf 30239724199943)) (node (lf 100949364644900102929465414) (lf 963883576398102606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 1004410481391730744) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178801) (lf 8117504222524730900500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033517067) (lf 3277149) (lf 6936777503711955402790) (lf 5033517067)) (node (lf 1499191) (lf 837755297698627612) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 105012756643852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250566740) (lf 1062972121162809418) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295474325) (lf 1335320) (lf 945863679390810160) (lf 14295474325)) (node (lf 12953559227) (lf 12885688384) (lf 12953559227) (lf 12953559227)) (node (lf 139103053766813) (lf 945860936114782244) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 7748371178268217606156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 963877534318641198) (lf 8560199078488010473528) (lf 221207)) (node (lf 5436399685) (lf 9298113876334496874550) (lf 5436399685) (lf 5436399685)) (node (lf 7047274535) (lf 122606955954218) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 738671705970737172) (lf 3293443) (lf 3293443))) (node (node (lf 1908921) (lf 1134992876326060056) (lf 8707809069770579001418) (lf 1908921)) (node (lf 5436465229) (lf 9298239996915272777818) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 1004410481660166204) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9887797112474035109892) (lf 3342691) (lf 8707854085975643488294) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 954848889352650780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2031830) (lf 860290892853379092) (lf 2031830) (lf 2031830)) (node (lf 16577880247) (lf 114362028032080) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261025489527685140) (lf 10940022812) (lf 945870276460675120) (lf 1261025489527685140)) (node (lf 1564859) (lf 138552290541646) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695248) (lf 860285396503117862) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1139548160517701820) (lf 909804095509233676) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1237135) (lf 963877535123947578) (lf 8560172059089269456956) (lf 1237135)) (node (lf 129207314800843) (lf 1080969471202000960) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032807) (lf 122609640030256) (lf 8121032807) (lf 8121032807)) (node (lf 3490073) (lf 945837291111579668) (lf 3490073) (lf 3490073))) (node (node (lf 26941189349415) (lf 95662612267032) (lf 8707854110164899299410) (lf 26941189349415)) (node (lf 50033618214931) (lf 129755190755423) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856913457) (lf 936856481008582724) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293509) (lf 8117369123332002562084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1319053) (lf 3482023) (lf 7453367404769078444074) (lf 1319053)) (node (lf 16711688377) (lf 116559910174766) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 990896931314827284) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 1044956066809110620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 12483584058) (lf 7305793456577180106802) (lf 12550627467)) (node (lf 1153027620231119008) (lf 16643981408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 990896932522786854) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 7674692288364302270476) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 1080977173353726030) (lf 1062952873937961020) (lf 303139)) (node (lf 51132458688525) (lf 1080980466318344268) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266891) (lf 909832140035276850) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 7231970434992514236436) (lf 3260709) (lf 3260709))) (node (node (lf 1369155863667154990) (lf 954876376337989656) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8929206034056162730178) (lf 860285394758287372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 122608700784708) (lf 141303419347177) (lf 141303419347177)) (node (lf 3391821) (lf 7453367401470543560740) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 882795694703280164) (lf 155655)) (node (lf 11289920813158002606098) (lf 1117009263874179096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 860290892316508172) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 1004417079401119814) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 3228021) (lf 8560226092389193351210) (lf 1204243)) (node (lf 33539064422427) (lf 136351119769646) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956382669815962) (lf 1044957719029415956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 120959097798748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025429) (lf 13087801408) (lf 8560172053591711318066) (lf 33537051025429)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1062972118746890278) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 7453367388276404027404) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 1080980471888609364) (lf 8707773037675025088580) (lf 1368227)) (node (lf 59929625501773) (lf 119853210615884) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 990896933328093234) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 8560136008302017871892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 8560280132286187012132) (lf 4764852231)) (node (lf 12013838485) (lf 10469769244) (lf 12013838485) (lf 12013838485)) (node (lf 14295916693) (lf 945832893937762316) (lf 14295916693) (lf 14295916693)) (node (lf 1126035163082014898) (lf 1004417079669555274) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 46730922074131) (lf 3416479) (lf 1062950674377408560) (lf 46730922074131)) (node (lf 7010609527555859234970) (lf 116560715481146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 882795693293994020) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 7674512144379207122956) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 16107462768) (lf 8117450199120411656248) (lf 121508719730837)) (node (lf 5302181895) (lf 864791190456238134) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 936853737262678058) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 936825696092291084) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282355879) (lf 138549404860512) (lf 8707800060372300988486) (lf 12282355879)) (node (lf 114912858300559) (lf 1135020364117311566) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 936849883938816056) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195187) (lf 8560235087493820203028) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11476787339) (lf 3408225) (lf 7453331373773036159014) (lf 11476787339)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650887) (lf 860278798225293332) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 945870277333106768) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 107214866432024) (lf 936857579513495600) (lf 3691192343)) (node (lf 12953559197) (lf 14227767372) (lf 12953559197) (lf 12953559197)) (node (lf 138553297944732) (lf 1044925280483270692) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067180253) (lf 6789149493632830849036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778263) (lf 1135014320159031342) (lf 936849885348102200) (lf 778263)) (node (lf 180326886932548) (lf 1080966172667117626) (lf 180326886932548) (lf 180326886932548)) (node (lf 16577798375) (lf 107758515421232) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 8707601874500905631764) (lf 3178765) (lf 3178765))) (node (node (lf 10994736874783047434250) (lf 622616) (lf 1062960570519355466) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 105014367084580) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1004423675799896124) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5301723143) (lf 3342697) (lf 936842186350526506) (lf 5301723143)) (node (lf 66524816023577) (lf 8855419025868775440412) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961290) (lf 891794096455729172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440393833) (lf 1004423677276291154) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 927848736091652124) (lf 990907372917112880) (lf 1269787)) (node (lf 35738221944865) (lf 136353669906516) (lf 35738221944865) (lf 35738221944865)) (node (lf 843877) (lf 882810541465698342) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 1062926485121531916) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 113260637044812) (lf 8707773033276978577468) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 1080969471202164800) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145191) (lf 127550328922160) (lf 16175145191) (lf 16175145191)) (node (lf 3490077) (lf 7231925398996240449556) (lf 3490077) (lf 3490077))) (node (node (lf 61026049810447) (lf 954868679756480536) (lf 8707908158857985982556) (lf 61026049810447)) (node (lf 102158438020456222074355730) (lf 860277698176778252) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926084153393) (lf 990899682979577924) (lf 70926084153393) (lf 70926084153393)) (node (lf 3293511) (lf 7453313358275015016484) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 8117477209723059650596) (lf 1335435)) (node (lf 16308953267) (lf 131948912312344) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 882782499154460684) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255348851) (lf 990900776048754758) (lf 8255348851) (lf 8255348851))) (node (node (lf 10134659219) (lf 3252619) (lf 8707908131370195288106) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 12214435894) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057755) (lf 105013293514772) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1062977062656868447) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 13826023502) (lf 8117477217419641045042) (lf 51131384569877)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 105014769352746) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 8707745985290935238668) (lf 2105473) (lf 2105473))) (node (node (lf 160531180961796) (lf 1080981571400237142) (lf 8707800059272789360708) (lf 160531180961796)) (node (lf 51132458639373) (lf 131948912312396) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 1062954527366152242) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 7748515297854340235284) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1062939679798427684) (lf 1138699)) (node (lf 12684927125) (lf 783712102170083356) (lf 12684927125) (lf 12684927125)) (node (lf 14832804037) (lf 1004423672578670604) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867093) (lf 990902981514461258) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 936852081955274800) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718491165) (lf 1004411579561197604) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084797) (lf 8707529812508821061644) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 7674737348549831868472) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 100062001201206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 990896932791222314) (lf 15906676933) (lf 15906676933)) (node (lf 17248952513) (lf 945832895347048460) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368229) (lf 10469212184) (lf 1044943972986585158) (lf 1368229)) (node (lf 131405532717199) (lf 9298239993616737894484) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 1044957721445335096) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326259) (lf 8707854076080038838292) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624500363) (lf 3514795) (lf 7674737338654227218470) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 981870486714155036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 105013292957716) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1004423677142073424) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 113262784528408) (lf 1062958370958917680) (lf 12282159251)) (node (lf 1135012671898730652) (lf 16107044940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778331) (lf 1062939679261188132) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 6789167508031340363788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319055) (lf 927848737836482614) (lf 8707854095871248138296) (lf 1319055)) (node (lf 58829979623499) (lf 9298113878533520130106) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 122608834625584) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 7674611227969055965204) (lf 3178773) (lf 3178773))) (node (node (lf 129205167022219) (lf 14630469656) (lf 8560280156475442823248) (lf 129205167022219)) (node (lf 7584096337) (lf 105015977697340) (lf 7584096337) (lf 7584096337)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 936838887815643172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1695887) (lf 3309933) (lf 7231925411090868355114) (lf 1695887)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825607806998102042) (lf 1004413777510744084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528306077753) (lf 1062964973599031378) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 1062970465587003440) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 136353804124246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 7305739392490930634764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830173) (lf 13087014988) (lf 8707800054874742849596) (lf 6509830173)) (node (lf 51132727140427) (lf 9298239982621621616704) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016101) (lf 860288695843356722) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927))) (node (node (lf 131403384971407) (lf 113254932774936) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 747674510333100044) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225344864161882050265136) (lf 1044942872669577284) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3457353) (lf 828752499174735908) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 106663500726410) (lf 3227987) (lf 7748569349845961801764) (lf 106663500726410)) (node (lf 102816619585683) (lf 100066027552796) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1004411577950584844) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332435) (lf 1044957722384859206) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 3449251) (lf 891810587452260400) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 119858981978166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294557) (lf 860280998322323492) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 127558315049064) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 14362894422) (lf 8117513246216660074546) (lf 85837127663780156267462668)) (node (lf 97926681115943859833552900) (lf 9150449847353957941294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 860290894329774122) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521))) (node (node (lf 1315106069256880132) (lf 119859854442586) (lf 8560280149878373056580) (lf 1315106069256880132)) (node (lf 1695823) (lf 1135039055815114828) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 860290895269298232) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 7674755343157132083220) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3178845) (lf 891803990382477350) (lf 5033271307)) (node (lf 101167016476820) (lf 7822239228152575868956) (lf 101167016476820) (lf 101167016476820)) (node (lf 990909030104334484) (lf 1062954524816015372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172250681428) (lf 1044957722653294666) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 13087014947) (lf 891820483057057840) (lf 10537312403)) (node (lf 68723570860061) (lf 116561118134336) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715324264476) (lf 936853736860024868) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 68727329366109) (lf 6936714439023520940044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 878301994572759086) (lf 891813889074315320) (lf 270359)) (node (lf 126457663250626) (lf 8855364996966898057270) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8707908114877520871436) (lf 3219847) (lf 3219847))) (node (node (lf 1515685) (lf 981870486713761816) (lf 8707800062571324244042) (lf 1515685)) (node (lf 8781650092566125265038) (lf 1080983764853325914) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573168874) (lf 122607895478328) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522871) (lf 1062930883705405460) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1206980094170578948) (lf 3228003) (lf 8560226090190170095654) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1753300) (lf 1004400583371014164) (lf 1753300) (lf 1753300)) (node (lf 16712130775) (lf 1062963874087403600) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301653) (lf 131954482479128) (lf 990902974870536240) (lf 31337759301653)) (node (lf 516151) (lf 13825212494) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 90167738884132) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910140) (lf 846753699786522636) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1269903) (lf 1080971125167358006) (lf 7305793462074738245692) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1135009369001033786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 114355585286192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 882786895388868628) (lf 3375385) (lf 3375385))) (node (node (lf 1053944578863022218) (lf 16912449560) (lf 1044949470544724048) (lf 1053944578863022218)) (node (lf 1728595) (lf 120959097626716) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 1062939679261065252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171597) (lf 3408241) (lf 8560118005998136262698) (lf 1171597)) (node (lf 1581241) (lf 105564793733166) (lf 1581241) (lf 1581241)) (node (lf 138003542139083) (lf 945860935041040404) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 115456506323026) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 13087653934) (lf 129750157590576) (lf 14698127515)) (node (lf 1153027620231151800) (lf 136354072559706) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 945860936248999974) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567))) (node (node (lf 1319069) (lf 981897981551394894) (lf 8707854098070271393852) (lf 1319069)) (node (lf 59928551710789) (lf 1135020364117164108) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 1004410480989077554) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 8560117993903508357140) (lf 3178789) (lf 3178789))) (node (node (lf 1071961176664227982) (lf 6443073560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 1004396184787566604) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 1062972120760156228) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260747) (lf 8707709969688055742500) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 936838890231824420) (lf 2483200005)) (node (lf 12416606373) (lf 113260167282716) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262509879316) (lf 936853735249412108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 108864469893190) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3187075) (lf 909828284765110320) (lf 14161436819)) (node (lf 138001394393259) (lf 138550679928886) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767885) (lf 860288694903832612) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315739) (lf 129757338304620) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 1335392) (lf 7305793459875714990136) (lf 103914654638221)) (node (lf 125358554259650) (lf 7084387493895012302902) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 7748569336651822268428) (lf 8657969249) (lf 8657969249))) (node (node (lf 56628540203047) (lf 131948912312355) (lf 1044942873474957380) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 8855401038958056620110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 891817741928415288) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211569) (lf 8560226080294565445652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597722763) (lf 3293533) (lf 7231925408891845099558) (lf 9597722763)) (node (lf 31339772796967) (lf 7822257242551085383708) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248573974) (lf 76973599350796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 111063493148746) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 548888) (lf 990899676335603760) (lf 116558702747794)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 945846088077295652) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 8117306059743079727116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 981891932828155950) (lf 8707773031077955321912) (lf 221199)) (node (lf 7047012421) (lf 981884780768084022) (lf 7047012421) (lf 7047012421)) (node (lf 7449927719) (lf 105015306240048) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 6789140490831622602772) (lf 3318163) (lf 3318163))) (node (node (lf 127555698213028) (lf 11677319192) (lf 8560280153176907939914) (lf 127555698213028)) (node (lf 53331750412365) (lf 1117024657037197408) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 909830485197799484) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 8707610890496253411364) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1207006483456303108) (lf 3178857) (lf 8707908129171172032550) (lf 1207006483456303108)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 2031828) (lf 882810540257738772) (lf 2031828) (lf 2031828)) (node (lf 16577781975) (lf 114356994695248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598996) (lf 10469531676) (lf 990906273405468720) (lf 10330428900450345598996)) (node (lf 1564855) (lf 117661971955796) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600452128) (lf 1004400584578973734) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060608667254972) (lf 936825693676109836) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1564823) (lf 981891933633462330) (lf 8707746011679214305340) (lf 1564823)) (node (lf 120410416439435) (lf 1135012667535753280) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584161893) (lf 120959097602096) (lf 7584161893) (lf 7584161893)) (node (lf 3522841) (lf 990873288056373268) (lf 3522841) (lf 3522841))) (node (node (lf 26941189349391) (lf 100062001020952) (lf 990907374527807570) (lf 26941189349391)) (node (lf 102158438020456222141603906) (lf 12818743391) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 1004417079266902084) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342661) (lf 8560090981101837107236) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1712269) (lf 3506545) (lf 7674728333653995716650) (lf 1712269)) (node (lf 1531963) (lf 117659421818926) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 990873288258060308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130745) (lf 1044957723861254236) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 13087752250) (lf 7453367409167124955186) (lf 14698111115)) (node (lf 1597507) (lf 16912449632) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 990883183862710310) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 8117414146134136815628) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 1117005970372755534) (lf 891820486144081988) (lf 319523)) (node (lf 59928551710733) (lf 1135023662652096588) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 1004413779524010034) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 7305757411287486660628) (lf 3309861) (lf 3309861))) (node (node (lf 167133284016174) (lf 113256140750872) (lf 167133284016174) (lf 167133284016174)) (node (lf 8043744303020015894674) (lf 801717705861644300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 909835989198389318) (lf 132507057856721) (lf 132507057856721)) (node (lf 3359055) (lf 7674728330355460833316) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p37891 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fa18cc30906310dae186836a86cb0c341b24363861a0d8a1d9c4d907650ec626c83b0876f13641db425785be095a12dc2df04b5097616f825c87fb0c3c1fe42af85ba0aba154c2dd05510a9e16e82a6835b061c0d641d78312075a202c30f08090ffe18783fe86730c2c19c445189ae114212ac2df04a9096616f82588437062c10d41d98312076219bc30b066d0cce1858332866b0c2c19a4367861a0d9a1b4c30d06d1100e187840285ef0b6c17b42f985b60be217ac2db05e9121e26a848689071354241448189aa1202242c4d509090cee185833aa59f0c3c96752bd83124af2165c179059548f616f923ca607037c980c8490eb3225c3ac476d8eda0522414c7b5109e20a23d9c8970f654bfe2e68602a5fb05e417d45538ea6222a2a5c5530a961a1a18fc52f063d4bee2d685af0a210cee2aa833aa5f301c400b52f7899a1c8c27050b19ebe42c40858ee2a5eb1c8c25180ab23be4a2497752f38d3612f436c4401861e1002978c2e100da488a977c16d05664bb60758112a327104c8c952eb81fe01ac0b352e98e36128c8ef816f10a2044c3b4c7d30ed14b660ba92d8a5cf1a7415444e5899a1392972c5c90b8e1442971c849112b225c44a51df899a05bc25184e09e3b0ddc1c88f1ca3373ec48cd841123bd4b8637986fb0da910063128400a5bf4b5451552dd992639e42088dfca5b743147b2841121d5100604f8400a5b3133439184e124da0bc296bc30d0b26144296acac105662aba155c2dd05551e563e38794a5a70254201445989ae1162968c21b002e072c07e82ac8db71bd42c186daa59f135426b83fc8a9f154c2a7870c840f060c10352cd861e025420052cb8d3a0aaa964c72905f14b1e1878400a58b14442c186d6a5870c2c2a48336855b0b7415652c185ba1a7415652bf81ea04c295ec593009e075a0fbc2e103ed4aee16d817905e94ae60f992b78baa174428852b5830200d40e452b3a5664ad478583771e654ad695992b506ea3c3a95ac37b25673c6c78b838d1e0d4ac61c4838506e6460a957cb89172e123c5c752ad8e261afa955c37d06f24662954c01d25494a9e0c0803d03914a9628f83168fbb210c3ee52a38116007c2099235246202ca3a9c8430ea52066292819582fa2064439877d03291d563e3875490ef1c4c347859f09321b042f888a5114e21da950c06d01090b2e165929f8e520bea94ec71705dd4a6e0bd82faa533147435c85a8a52f14842bd8181006a065c0e3878b0eed4a5694387250e194a4e18584d909ae0cea948c03d038d1e9644f87a48e8b2b342cf8afe8e87133441088250e8a1d0c422880309c604e41d0528f813e1012125c2d7049549ae169926aa51b01141b2528b89ae16ec00b80f102cd1e5e4568796a513211c3b1c8a70ec5218643087fea50f1a6434b8510a50b2874941c49115954a062c585d8a4ff01141b3527da1c60ddc8695277a4fa463c93b9180a4fb49f41bc83771e4949f68db83911e2549ee2c7836706c6003c34f851085fb0b6c17e527981da11b293bc37f06ee3c221dac4d900ea0ed293ac04506d149ce939918f071e3c92939c38d07263c22938cf2123a20e448c5526f8a52161c2da526d8f9e2136427884ca4d705d41795269811e005a933c69501de0a4a09ac4d505ba1a9c38641338266052c09a524d89e649342d452658836022405a52638b9a181a930c17d0eee065292fc69d0e1949760948062a4b721ac3bd5259904222b43ab525789f613dc1b452558d6e0e4c2d452538da616da928c4fb09ea0cda927c4f3249b21a444f8852a4971adc20c863a832f05f400d8196a49315e42d25247820602d2922c29d02cd490e3ec886b911e21aa920c6b90c7548fe08180bea47b198c06982588fe31fc444f87d48637004418d523b8a46008420d8316a47317f42fb870ca46f104c04580b4a46b14940cb523382de0524270876b115a2112918c77d0ea321cc3a8522f8fe2227c3a3522d81921914915c0e30cee48a63ae884f1135489e2e58606a44b053c0a681f70e06096a911c5cd03ed488616b80c70c8e093433b921f8f6222b4449521d8d36120a90dc5731ed719ec305c6810e1916ae1868f6a8b4f16ac27485a68c0b181437a860a9ed7164c02783668123088c7b5408f8122023c0b352198a5614bc81552178f4a227c44143b58bae0ed290ac2e10bae07da0fac2e103e9484e4e489bf0dbf13642eb83b88dbb1b7437886dea42313641da47e78f12210c3f34861915a21d23f0c89f0fe11cce39987e08f17227c3c5473b8e76206239bc73710c11eae39d87aa8fc71cdc3f1520f861210cc18c520d861214cc18d47858f0a22843d3520b8b521fc444f8868a41322843c247f9861214ac18d41f185c207c239fc73f0ff1481e3c288a10f194816219831d86120c723c1c89f0f05480e184831a8f1f223c3c745bb81a2005a2dbc5bb09ee16da900c0cf002d0bee16d82faa3ff1a6c07b8482a3fb181c2948608a3f71eec45688a285e30b4c17851678bd217948a9513ba2ce449c1bc913aa2cf0df41c79120a2bf457c89f83912241457e1bf837922554566186830922be459c1c89158a2bf0dfc1bc915ea3f3053c0ab8130a3ef1054204914a832705f40c951f58df21bc407a82aaa3e747cc2f285df216547ce85a85e922f547c61e583cf078a2dca8f7c17505dd) (ReplayFast.packedGroup 6 0x1c5498952f9a5f207da9f2c30f061a12029f1c07503ed4f86327824aa7bf0ed495e931ca6f74dec40148078ede201a9eec0fb02cd4f6e0ab9210a7b309c417e86f30dea4f429ebc7670f811da607586910ed204529eac2d50f761d0414980c1040609629e9c15709094f3e0d381f303e21c0c9e753d1834e07dc9e7c15d04b54c7603a931ca79b01649e5c74d0fbd4f2602781d4a6df4dbc17953c7a6224c229e2c59324214f0e08082aaa78349f485d53bf904a21229dec82f108d4eee17881150ece1f3a9dcc821108a139210bc217002d4ede030928aa76b0314061820727671eac39c538581d64e129d8c0f101e6005a9c2c2b727094ebe211845ea75b031c071529f82f64a7a9d5c82f10014ea607a92c0a74f139498080e490e31d3443853a59dc63b641ba8edca7470de486153a18cb61c329cfc34b273b17141cf461f8c3e1c329cdc7370ef14e6639f8772a72f007402e5395a72a0e3c1be90b8a72b42fc1bc90d6a4c31cc4930539381d60acc08a539185721c5c178538f90924e363f68344a71712a438a84e2a7131bf4156538781d64e163488294a70716240e9538182ea1c8c272537f8e5e18229bec7ef1095488e0d3825b02ba488a9bdc825087d4de6272930101c54dde0f881f70ba2075a9bac0eb022a1d8c42384dea6e71a541a5846ca6e30bbc9b7d32501c54db6900825aa6d701a41d053698d4e121a9b3c487090a0fa426453658646193c9b1c0cd087d22a62e081f9268e22042f847698d821da4454536181de1a5414a535f81de11b29aec1d5055d4c4e98984e2a6b7032407153598eb203929abc0f709094d562df839ea6a7155419c535181da12749a7c68f08d94d3629093052697496c2d45327a64e17c29a4c1010d4e1212372c0ab022517d63af88348bdf17d437285eea68f05b49a05345a67a4d0e3e7884d09c94d0639082f0a67f01b40fa533d8e460bc299dc10d1ec14ce69448114a63f01b498f5337a4da138a99ac6e109c54cce43d85f2a66342fc1c28ee2a65f0114031532d87063b62995c69b09094ca62df8323074122063e88880a64f4c8427253258eba1f3a991c32306894c86426887ea63f17340fa531d8bae07d298dc5b90c054c66295831ca62f1cec3ed53158d1e11aa989c6c126232224423530f8f9e213497b530d8fba1dca975c7950ee94b4642c8844a57305e417e52ab8e7a1dca954c14910b94a962e583b6a54721cc2794fd98d1e225a7e5cfcb0a463f6294ec715252312a4984527b881e3d5a93cc07103e149ce14a92718f862142932c7bb0525495635f851d0d81492e0c592d0a4671334919523585c24ae2270c71b09c1489628e924aa443149492051ef8a3a4952459c265244122c69399270915f135497548ad86fe4aaa455c3912551229e169929c914b05f495148a186024a9244fc5812521225e267927891230544912488f803e48d243ec5250325213e186927a9087008493248338a36064a048c22f0121063e0be818e85e70b4c17941c9830207220e3c181038d0d6e182835a89c71334271424d85ae09320d2c17f034906860bf81a0834705fc0d14357860a0d5a127c2d7049d092616b824885230b5414841eb85b207aa0f4c2d903d106460be81908413060c10447d385a647ba177c2d305dd0bb616982ec862f0c0418b43e3860e0f8a197c303065d0f7e18383de87cf0c1c1f343e1860e0f82234c4cf08d111b6267846c873f134c1cf4467899e119a3b7c7d30edd1f463e987d08f871f4c3e147b78fa61eda3cdc7d30f351d7e3e9875e8293213c0a44767909e1d9a3e3c84f10651d76427875c80171f1c00547a38f8e1e8a3c0c7c70f011d363e3874c8f5f1f1c3d7473d90861cf241fc843107d204642188108e97210c3a5481b9086206a43dc87d10f5201643e88048fdf21f43f7479990fa1e6240fc897103d209644b88248fdb225c3f64889914e2292417c8a7105d1ff645387fc8f7b229c3de4859915a21623a0c8ad0e8120b6456882c904322b441047ff915a1ffa3ddc8ad0f751ec645687b090e721cc444483d90e620f23e2c8730f8920ee447883a901b223c40647f5911e1fd23d0c88f0f411d26447874890172284405479f91421e7a429c89f10a51cc644f87309027227c40946ef91661bba42ec8b10ddd216e45786ee90b322ac377465191221942279c85909e5215e42b84f290ab2154279485390a613ca3bac85d09e51dce42d84f282931dcc0a447718ee205223b7c77502911dae3b781488e831dac0a4400b8e82002a39ec73d00151ce639c800a8e6b1cd400547318e62002a985c43506390a5e16a8296851f0b54147429385aa0a4a14ac2d5052911be267846e88d7133c235443d89a210f221dc4d1087510fe268843e873b134c1ce43a189a60e821aac30506a90d66182835886a70c141a943e5860e0f92984c4cd09c1137626684dc89bf133426f431f86120c7a97bc17525ed4b9e16e92e6a43b135490e52c985b64b2236dc6fd0db54b5e0c492d6a5970b7496552d3861e4b4a935c72324d54a9e2c092a6a60f05ec950528d861a4a32947c625251d49d61869274a4770c0491d53058a42065a933c2d524cd49fe186927ea4470b8491152058a56481290cc533243147fe25e91fe83e70b840f943b989b20ee20e8c18903a107560c481d483a706240e9447f89aa)) (q (ReplayFast.packedGroup 6 0xb4416f82e105b6014c0919485059e336c35586d5091229dc4828aa1151a286c146828b0482045c3b085c30c6a22343c092050326008c67345c38a4a05f433688590322170ca1049e7a92a4d2c1128cdd1a12184ca3f8c950a4a064c3be887313ce18e431a86ab2696342416e82db059e049c902946719f9279ea4a934b1a120b6c4f384070c5e2b0c3698cfd2632519e20a8ce693cf34241158ce128fe325429281930efa21cc1128cdd0c260b7416d863b0d56279c05e82ce93cf0b7c16d89e6a69751fc64a82dd05be3394a338cdd0442024c6708d0904361494306934b28ca52540c9877d10e65244a498638a92b51fc64a80232916339aa32c2dd05be024c10d862519ee519468454938d7633f416f82db0c5e10c44f3cb2504ca279aa48c2dd05be024c10d862519ee1834a3f8c951a12149431d9465881e4814673534ba8ce337416e82df0126086c3128cf70c1a51fc64a8d090a4a339468286b926961df4439863b080e103ca32534ba8fe3254684852503211e6ea34947f192a4c143cd934aa8d315eca348cdaa8db21ac2d15467a8fe3254a488d050a4233940c887770f165224a488d0519ca51fc64a82dd05b62fb400d9467154251b466d5491a89a3392a47c18f291b518c02c548b8a52480aa26c2dd05b62a84a3c944ca8db51fc64a8521260a51a43bf877b0e9621ac3cd805f056e16a23cdc393072233f4673852b28d91bbea3f8c95260a1dec43585210b461ae468441e98b8207a43cd86eea9130b7416d8aa1290a5132a43c26113a9521616e82e128bd520e299831ca9031fe4673547f9a1206dc67086f90e0e06ec68186870cde275416f82db28fb2b04a3dc261153951e616e82e1270551de6818d0919ca1c0438586f90c06341436b85e128eb1ae458154738c260224a3882070f5a1e943a988830166099c31c547184c6098405985530c7151be2f085a4a8db0e449858ce6a8d700d402e546985ba0b842ba857903b2013c678546785024ad62bd92b4a8cb4c6467354638e921deaa30c4070639517e02181d0a8bb1de439b877b10d6146c2f0945ca46302cc9188832a8bb16942768562a8b7007c0599459a462064aa2bc441259951562a48338a8a7186c04683e2a8a3064ca27c63910e61df2a26c28119b5512e3098638a54b0f4c952544985aa1a4442c54478f621f22a22c501066e5102a21c189030e07caa20c3f908a150fe39585710c05187e311861e8d831a44360543d842a08daa1dc01f031d4e76034939ca8731cec27954378de61c0c30154358c8a032421f543382021a9c24153eb8e2a4faaa18c06b002d50be075942d8d220a4aa15c715091e138aa14c48d06960efc8d9424d8c9e033412653e782f64f9aa00c2b715592d4e0bd806d16a65002a13c4a90229509606494238c8a10f2a10c7810ee9506e1018238a7cf09e439682fc8ed30adc3b44b8b891e2e2a9ecc8491096225443d86770dd617aa9ebc4e5283a1ede3db8850a4d3480400b820d04b1484e021818924d12ef63a28afa96a7484c021817b04ee0bd415e81d70a1201b417e86f503ee066c16382b10e5e1cb437b86f10e1e0b6c9ec81c10312014c9ff80170132505c5a9941b15f92d4e5de8b53135e285c51483cf24e52d4e5a99339284649cc54b4bbd955e28ac9eb8af696a705bc99c8bbd09524c2442287bb270e0f3c5a94bbd879e2ef299cc16f01da124499c9308a7af05bc9eb5213a7fe01b40bd82db260e500413b93d905fa0bd438786f50dee1cb439782b1058e0af4909527384ca460a909c1c10776484c57e89d5160a2abc515817327161a440759272a42701b40fb819b257a07041dd81db2842075c006804b27ce484c0b35423938626bc4eb80eb02de4e2c3489272a4270304224941b099a508c90989c3135e27044e989d70b7e0b540b7864727161a44968542382e64de42728265108a2a2c50b8a9f0f764e1aa10c06d03ee06bc0c48509039a005c047845d0b76059c04d82368e87484c4e689af1382274c4eb85bf06464d942548742a83f2a6ca0ec265018e191c126541b93a22bec54c85611165506624784a91449505e95e8189090e012c07d81d70a12005aa0ac0d308a14c4e3479312a82705cc07151c1818e032454a5183818e500a04ed2b3115a460c1c891c08133027404c8166a823167c582528587d21172534d285094a129c2468a68a81f1784567540d93ae167c4e9540b8182038a4dec9bd094a12a44d949bd93f6129c4de54098722271aa03c0bd0255501609892bf01e6075a52fc4a5094e127c52f4b2d818e032459654038e364de60b99378a80307d413b86f505f94ffe164929ea7fb03d4160812aa7f70b7407a8166a7f303d415653c58de21a8435291fd0a2126960ea85cf278925ce4d28972a7ef175c03a83b692e725cc9fb53e1819a4f829fbcb95079e2e429f9c04327e526964b989a4a7e716240ea49a587920f2c5df497387761c9c0bb93f309b2172c03786070c1202141db92110b5a159c030830b067249d48ff83f7002e26941e48972a7eb2b441e48afca7530b149d453f395fa0f0c56d533d82ea4cf29f8c69501de1eec14a535f8d2a4d7a9ebc0eb0d2a124414a93d702294f8e2eb93e2a7df038c3ae87b481e3201442540b981e202e409653ed894205cc9f5d30926221afa9f4c7b70ddd4f9e06a8166a627) (q (ReplayFast.packedGroup 6 0x64c3bf874b0fba52446238e13067a0c4c728870b02c60f541dc807f28ee30c46999493806a0162a48c301114222ac1c1948b986201fc7284e1f9c3e37e26ffcc47067e37fa70fcc47067e387aa44c023060252040c192310ee9520616f82e10a6e06b26a5c57906ee008c62381930ef621ac2d2833f1a9551fe19f8caa9a9717846a5547785ba0b84a32c593009e0762918c7811065481608b920305c20b7c27a81ac9a1315ec4294d03835a140410d4cfd811618441f14cf789a601a40a44cf5811248c2673c3e519bb206c3bf4c958e020564212842f0905311e16f82e117db15540d647c58b0e49d208bc7c519ce045c9078c468f8b337467e8c95071e2fb41c087c4992b337467e8c95082a342264ad47f192a33c60118527062e1f7c676c78103253376a3f8c9519ba33d49028ce70a4e008c0c9877f0fba33c418b8343067a340c67685490672110467b4cf1a40a339c66e8cf5022e311c1c2836d17da33c4a1dc125265d481608b8c4719c310d418c4cdd822e311ca3f8c9502be1c1c6708d032876339c293802303261dfc3ee92050862519418b845708a2519ca3b8cdca8cb33846818117188e50ec673947f0862519467b809508be02fc3428127046533de67b840f1a11337608b8c47086202549698cdd08e233c2a3bc117188e50ec673947f192a008c293819308621df443987010e0e18346848627012a3374678847109821aac31a94698cca117a902c117188e48142158240a40b3384681870102b24b0c1d18cf1090e4812a26c12500c550ee295930aa40b045c623947f192a10c490784c319ce040c092852700462fb40c983791a0b00dc3bf874b00b9338608b8c4708623382672c3a30b553386a3f855908be09ec0df4cdd822e311c1bc8bed13c7049405f4117822e101c684841b13c5336e238927493cf110419c42bb880e117a120c44108ad045e4f3947f192a007c15d87770efe1df43d2875310e602d40598cdb1a12045c0b682410c7618e415c871704ce33941778ce10f9608743d98cdd283a081a66dd47f192a14946844b238da6170e09482ce857751fca1d8c9483d31dfc0c941179a120aec67e947f192a045c681851b03d2007c0c9877d10e61dfc3a989e70482106405a863b0d562c8a15dc2bb0b86278e18c8ce68b87342415d81e90836170a15dc2bb022e340c2178ce706861f1603f8cf485771f1467389e3085e0aec3e2831f19cd278e5f681e9014605440ac82db19fa04b40868a1a857751fc64a81171a06146c0f4801f03261dfc3a989e713c602d415d8cfd0832342215dc2db057633944f186b503d2279ca3f8c95003e045c681851b03261dfc3a980b5080e34145f68d09156648dc67b837f19e211c426049e39a0a1f146738bed28fe325408b8d030a3607a400f81930efa21cc081810d19fa3424120842f13c62f2431a49e397da040c0f4810d19fa1f146738d09085e278c08b8d0328fe325428d81e9003e064c3be8873048218ec5e4c6ab0991278e0f48d0928d251fc64a81171a06146c00f81930ef621ac31785610b451f165f687c519b60aec672947f192a045c681851b03d2007c0c9877b10d61dfc3a5875313ce0b7417082db14ee2a840e289e31a0a2f241c78cfd0da60b3c08180b5083634225e4d47f192a045c681851b03d2007c0c9877f0fba48ec68449e385ba0b6c1c885a90dde51aa3e2c2bb19ca51fc64a81171a06146c0f4801f03261dec435877f0e960b7417082db28f2074c0e88d050aea00bc1c8805d0b521bbe081879a85773424158947f192a045c681851b03d2007c0c9877d10e61dfc3a980a305ba0b6c120823928ce33dc91b84130c760a1615b8aa083d351fc64a81171a06146c5e482dd05a20b8416d8c47240a097c115822119ca342466e81910efa1f14a4086670cd60aec142828119b65224a268a7703a62fb468294770aea07a437742bb85ba0b7c16d8b1f13c60aeca0e80c702d61ed43ae80dea903481413d82db1581276e16f82e105b62c1c13289daa40b045ca3f81be822f51fc64a81170a4e1484673948b1a092c8e08182dd05b6043c1678ce4822f045c68446b5859a286a2e1c2db156d045ea3f8c95022e007c0c9877d10e61dfc3a989e705be0b6c12085c319fa106431d92051519170e120947f192a045c00f81930efa21cc3bf87530d6a170c591863a8483184c1208cdc9647045c4f382df05b6481459149e78116022467b946719b91ad6a3f8c95022e007c0c9877d10e61dfc3a987770f4a279c35a8cdd0112184c10385c30c764816a3f8c95003e156431c80b30e2222ca35ad47f192a045c00f81930efa21cc3bf87530ab20b7416f82db043a0904a338ce519ee48dc20988a50c7618e435a82b711662c7a4f3d47f192a045c00f81930efa21cc05182370482519c67b84130c761aac90289e717d9519e16e82df2697027c312821aa40b481468285292406339c1c2837919ea33c42ff85870b6148161c8948093cf51fc08b80a3046e090411d8c95003e064c3be887305ba0b6c09485c30c761e6e35582ce8b87106ca40424185ba0b7c30686110436027c67b4117988e279c682947f192a4d2c68485250482045c3cd8bec8483342416e82db0d561adc167812719f9045e62389e71a0a51a49a5822519ba3424309947f192a14941158ce105622f2438082dd0df2) (ReplayFast.packedGroup 6 0x2a2425f8a14962f39a46a1811703ba1be416f870705c20b6c0dd86871b9219bc58b9487161d39a616e86f90e0e0b6c7148c4f1ab2008420d8611011606ec3438d650cde4b5431c8553016938fe6f994791a36088c10f8db9296e3662714c11705c20b6c71f4b1f81b2045c17082db163e148c28e8ca51be6088c10f94791a8a36e46cc8e3f1a352c7e06c8df90a3e276608b82e105b6335474d8223043e51e46e68db31ad638fc69c40d981b2149c2928df88cdb008c0c945f5862e490c2d240d98cda008c4ec818d28ce0b7416d85f501b231dc5f08c8f081e18440c9877f0efa313c3ee8873062e18ec3558b1f059e045c380815905c204a4a42848318fa312c24c81dd15012c7e12f823a81b317d4336802313b20634a3381930efe1df43a987dd10e639a406c8b1f082239d258fc02303261dfc3bd87a10fba1d4c18b802305ba0b7c714821b163e021c9234e29822e141ca4894b31ad634e41e594b4963f0b7416f821b0f37003403140d9a47601fc20d825f28ce062c16e82df04762c7c06c80b3010e022c10d8e450a1a0db400b80451c51036620d80d90f352c7e20d946705ba0b7c91b80b51c8a021c1c18381043639bc731850709f21b4c2dc479b85620b7416d8103163e1e6c31e4b1fa8ce080c16e82df05b609941338b1f164a03ac21b8489022a1d843dd8293285e183c31d4e698046064c3be88730eee204ca338c250116104461e861107c618e421c8e1f8cca11722fac66d13b217d470f802328ce39a46d494bf1b6539a60119467037a39a4a5f8e929c3f320c0de8c589bc314a470f466d93b217d4a338de118be007c6fc866d297f064c6edc6110826022c3bb877f0efa204c3a9887307c648dc05986390c7605ac388922c8cdb1844209801f0116303416e82df05b6064c3bb877f0efa1dec409875310e61e841f29237016618e431d849d01b20994336826700fe2c7c6a28ddb0ed2179410054bb88264906308924093b317d4a3f8507044208944ec8c0d29763662a5ec1dd05ca07eaa5dd4911a3636e4a5bc11705c20b6c6a28e3f83ba0b9453b49d980462764676cced11192766112947f09f2141c306946713b2309461e8c07081e18ec91086ab0b7230da4ecc225044251fc27c85070c1a14040499467031652dc71f8665292252f431d89d91a2e1aeca5d8d2e93b3199401184f90a02045c16f82e1297e37246cb81930ef61e842b985db1a8607740fe826304ce2762a5fc60d0c76008c286811702fe21f435d87770f1652fc0ee89db113e368ca60c045002d276e08b82e503ba276aa5fd4bb1abd52f601181171d2636cc6e68d3903261dec3d085730bb635ac17281fd83ba07f2a48c2dd05c2524271fd467012652dc011947f0a0e1834380815903261dfc3ee83170c7252ec2418e8724ea0dd471f54bb824a52e621880bea96f101ca5b8e750812278c74354b7880e103c20a89e31cc517d60c685f5044252e2a4ac40f0c71307e33786388beb52542fa8be118270d0c03f8c708beb52540118301022e14f4a33817f10661ddc3bf877d0ea61f7443994b7083648ec1a1833f182617d403f8e448beb204c0458611246e02cc42983e307ca18e431d816b01920d3c347849b112e19bc2fa80e29827204c08b817f184a307c609808b0c22214c1f183e508720d3c19a83a3183152dea5b8c3ca9731564a5554b7868652ce03f8e5ca957045c0cd81bea92b0644606877d0ef61de443987a10e6e52cc6f994951be6045c29e8563295637e2a59d4ad1a3652cc6a28117296b07740ff54b39a8a17a403f8ddaa963346ca57c1dd1a8952b616e82e10b125242a55d4671bc219bc3088d99043a08846dc8c5f082648828f7c57b23dd52a62318358a94f003410d54a58322528e92d85a4a94352340c94c4784c229ca08bc117036a311aa4fc12300c55276044808b193a519c65e549b8cca18e2a4cc035006e346ca3b8dd4a5d7161c902c5290bfe16d270fc5ff0ae5311e08b81af188d38662c092eb254d348613282671519311e9028c471a42146c28c8ca49a4337b42938cc8988f481408b8d211c32311c6f681b31c3d525e3d9876a9c3f008c0c9877f05be0b840d684f509fe14042da870b0df218243ee80230b723a4ca4c86d31cf6105418b838f00fe30c26e7c4ff0b61311e08b92051c32348470f8c471b9d522e4028826a90308cc09380be988f348470c802303261de439b8c4705be0b84a4081b3035a13d427f94970ac619bc19f8d9e9b9f064408b8c47240a373c29d87790e6e522c2b1866f03663662a45c11705be0b842ed948aa93308eca3f8232a92f176c2da4e1f822e481470f548b835a522627a84ff0b6951fe16e82df2737024c10d4e51a452037a70ccc47194a51fc6644e138b0e49fa704c41b19a937fe43986389af313fc2dc4d4b8cca158a690d4971a4237b46528df3188e373c29d81b31a8a36642f0866f03224e6c2b14d21a92e311c6bc86131ca238246558c471c32352ca448dff0af651dc6904e09867e39426bcc301292e311c6bc8e1319923a346c5802328ce39a4207948a9af30c04623833f195635e470c817d0046519c7048611081e064c3bb877f0efa1f7443988a10c7652042cd8852a92f387c74954958bc23512a45c1930efe1f74455833d291539467288cc8a923010c0ec4e5180463a3438586f90c06)))) (q (q (ReplayFast.packedGroup 6 0x106c1458e9298cb31f4647840f18ee045c65185370a86279c6324c5d822e14f462e8c9d18fa323c651c52700460c0408b817f0c26103c0c98c770eee214c2ba858119b631aa64ec415191d317620b841b18ba04a47434c5d8a4e008c0c9877b10d6317264bc16d2775317616d82dd059e1aac74386d31d3615ec2d185e11ad53166a428c4b083634e20ced485033a312ca428d130112149c0118d391887184c377c19305ba0b6c3bf877d0ea621cc05a86ef0c7530963098207041218ec31c823f048e4e1c3598677112a1efa0cec19d0f1e362c145c1bd046d081630980890eee1dfc3be87a50ea61f7443982070412210c05983170c7618e411f8247051605ac2578711022a19dc44a8764833b309408b82dd05c22a9c53e8205038606724f1c5870a5249bc2dc85ff0da6278c638419d8a4e008c180817f033a4982612c2df1525301ea2c80b4978f02345e34be78a4e19b25e3c61b07c92d3e06c8238968733dc42e4b1f86ee15e42d4478f86861e3a51fc0090411278e1c08c7c913b161c2dc47a9868601fc72b478f80fe36022e1c7d11139087e06c8ca517ce087c64e8b1f1886170c66a89e30a46328c38082dd0df20a043c78087011a32f43d48a3f024a02f436c8b4e947f109c05f47a985ba0b6c35d8cc1024a10ac51f82b916851e3e140861304121eb43d487a510361e3c4418bc693c7101c4f14bc78c761ae435d8cd119824a9c65887c508c211c41f28cbc963f028c11c49d984121ebc3ba459585722ac210fc0d9194a087c64f8c9d17ce165416e82db0456310c66a80890042184c4ec888b0ea602d40818b1f059d2766291802105ba0b6c31d86ab059e040c09480b519821d4491287db19a20c5c1c083750b6e32dc65885ff008a161c6648367067e276258fccd50c26148c010808905620c045f38bc7022e0b44355863b290a220c445888d192e1e943a987dd040e082405a80b3062e031c145816b00721d043b08115070201fc65b49d9874632aa01cc17f0072009400545958456276210fcbe7043e1652519c095017d087e10f840719aa278e2078415197a330404a89e293b3382462145958b2a148c66a4595993a045c11f8be705be0b6c2ca8c4313b228cc5928267193a045c11f825f19aa08cc30986390246220c05f87a5010e081a519cc9d0b2a310c4ec8cd51466109c65e4a338c26045c11f82df05b6023410387ad0f4a206c44183e50c7618e413380bd086228cc24e8cc093b3045c11f82df1381221e2a489e690df068427782068b2b028c10fc25f046d036606c821f19aa036410f8be70b2a170ea428c968b2b0364a33821f197a184458f8be7194a103c437947f18860b7416f821b010e00340108015031616542e18cd10f8a11841f2881d0eaa221a2e1c0d928ce087c65e8611163e2f9c652840f10de51fc62182dd05be086c043800d13b218ec35582db297648942e14595997a103c30889d90c72199431d81c10602045c0bf87010e16056465884870b0230943ed84f3180e48ec29b853d0b2a0db46648de1196d309635580210ea21cec05a83e5020612742638cc0980f0c0408b817f0fb613cc91d85370a7a0ddc2888cc90a5233424ecc021081e222c3a98887816a040c031486fa8ce32f420786110a0e524464b886f19a2276458b863b1106204c1f2846124ea32c401e8581110d2c5e28384f90d5616e24edc7310e9d2766a33949d188608841128c9f1946141ca488c97197a103c30889d90c72276c64d49d9911a1e8ca488c97022e52f464d48878f16524464b8887022d21be2839491192e519c65e840f0c22045c2bd886f00125274621822519461ae431d88830f16221e4ec81c690df141ca488c970af613e42809467197a103c3088c071886089465186b90c7621bc443881b10d60f9458b9298980f141ca338cbd081e1844603888b0c761aac6124c078c22301a612c2dd05b61ae435b85c39946170c660486f8602045c0bf886f11161dcc2d186330a7a176c33285731991301e208881b0fba0f9491d8b1788c20ddc93a8cb093b3077464d421f93b2089c58f9467022e05fc111821f162e301c6cc8c591b52300c6cb830108361844045948529763454441888b0af6204c42987dd07c614dc2a1923b0872367c1c18377066636941d18da2980f2c5c11189d9044e2c7ca338c07181a36e4a4294b71a35301e6038be118ba52146258e29189d301e37c85970e021b5c6128d270116184420d802102a20564603812b2976220c44588130ea60f9491b8461021e131c6154d2785b652146938d171a1e1ae41728ac29a4f022c308841b0042045c17082db1a4e350c0ee8d2b28e229da695c2df05c229ca693d4bb1c52222c3ee923b070601fc6aa4c25984a370ca428d591c5234aa58bc21f044630f46e68db3290a349c69c49d981b22c5c4ec4d279c5235aa58bce3f162e30dc10f8db10446372ca428d351c5235a258bcb1f162e349c10f8c029cd31e0c0d14d278446301ca3c8bf31c522fe2692c66f25bd2c5ea3c946705ba1be438382db044e088c10f8b17189634ac68a8d170042349491b81bb0d0e34cc33792d49a4b022c308841b0e9e1d443a988130fb6222c1f2923b0c7218ec230866f0d561f1469985b71a4a17fc1b68d26962f045c16e82e105b62c5c62c8d97083635040ee8a7d14ee29d421b82b50566) (ReplayFast.packedGroup 6 0x52dc6438843011218e40b58109040e0194254863a80cb135c26584d509b22ec45d080cd284a0194412876aa4173a5c3ed88730fbe1d5429194d10d56108c26b84d5061e4a3c6c6920b098a321c0818842a9a33a5c26b84d5061e4a3c6c694cf8c2618eaa66c43108b1532e06481730e2a4c0c98454c99d2e148ca63c3170c2253163ed88732987135c4f854bf86ee15e440b873b0fea1f6c1ac8003114152de213920a8167106c20780b3190d519e37f86f709aa1304a3384c2a96b109496784f9063935e627a8d78a9670de418b4e0982a6056c26a84c31c1204aaa58c52f295f10bc18e549d884a0c725d7c4d709aa13641b28363001a141c202489391261f7a58ecb65175e07e458e41e98e9607a2a4dc4d509b23a46027859306d5280e7378e90936f1aac26340b3a41639b2058c4d5136e02cc35584c70206130420384d7086210bc2118c871be239b474b80210a46022c30880b10ea6222c4f8d49b08b902ce4db89f11d2252bc0598a03293902ce4db94af086202cc64354af93e226dc37f86f709aa130c26094a9859a1b5aa33c1290dad2e1626a84d906c613dc18e4a03973e0ddc71b4a01877e0f1c4fc406793de0f34500406580ca019c39849fd912a19da4f8c9fd136e13544f88e97241e10c46f8920b1406103c73649f19cde38dc4fe89b708622e1426c920b13e20f6473649fd990e39bc71b84d509b23a5ca33831f1be2106c50189f193e20d2c4fe54679d2e26dc203842f084637c473680210a46022c30894668167101c74b89b7016652762178df08167135c26a80210a4648ec3ef87db0eaa21cc059863b010e022c30684051cd9387e26b8e1ea923135c26a8e9aa90f135c26c8334a8ff12444fa5471871e0c5aa33c0b30aa7154c31d4a0d8dfe1bdc36a49b79cfe1bdc50686ff0db20b34a3384d528e226dc25389f4a8e3124424689b2a8cf13544dc8a0b093627daa2cc25904b6083c509c1ab0a21283673f8a0d28b2284c24c89f6a8b3123c24689fa941b39fc26a8a0b141a12944fa52eb859a1b625c2cb8525d6135c5645415a72a180a975d2eb1c6e4eec6f89333a72a4cca9ddc37906da30d403f8e54a74b184495553958a5e480a999c7090dee180a975c4d509b20d8c5cf84f7240637c25cfc4d509b24a347378c3507223a425c2cb8509ae13645cf8b9d17060f049754b9f970a0f3c26c92ea970b135c26c8bb3173e2e141df92eb87aa395296ad3210be54b4e99987cca4c307740d1525f812a1012923c4d709aa021c0458089185230043128404a417135c26a920a9bcf379c61a520b812a0ffa74dc30f251d39d660b833b17e139be26a84d91c7f161c1b14e0989aa1b4c2604de789ae136419f8335182d37865698acd091e2b2a6edc0c90e3a099c9b74dcd8d4e040415645f58af2147c2fa4dcba72a4e9230cc6190d2208226e1c4a50ce64b8c9844da9830e06140df4d91899a128431784e125c619ca6c7c2c325953616393925e9afb00b40d14d2b806e0df4a5446178c2e186c1494d27806e52323a7c8130e9d1eb640d87ac99ab0a640eb4cd1821648da65ec69b08fd32c62c485b49957197c2884ca38216301a64ec58706cd32262c9836898fb0e2c2ef85a498ef176c1ea4c6b806e0dfc02c4c5f88be309462ec72b0e19315626080f70991312e26084c9188703dc2434c2588be195c22b4c1384fe075a5f0c6ab0c750d5e01b857906ad2d3e0be881d0f02223a591c88b0ea648da4f1c27b08bd1cd60d292090e690d5e1bf83568f5318e43d483e291271d5405947a988721e3e332845a8f0b013402782ac8ddf198ca0a46b389ea170e1d183368a8300dc2bc837f24160d5a168c1a303fe1e843c3428b88e24b4a0cec0d9033a08e2102c20910860adc31d419d81b208dc10f819d080e03641028bfd17c230f430980890515081610f86ef0a4e008c0ce840701b20814168853f0a82361c3c78d8b03261dfc3ee831707020dd46c092eb1af91506a42825f0562149c011811705c20b6c04485411a7235ac0ee81930f0a29dc3bf824704f61d4c4df8a87016a05ac38e82ef0b8619ca2a0c089188514fe16e82db16450b46293802318aa323c3098c131906064c3bf877d0fba21cc18b863b13c61aac2db8c6b0bfe0db46384205a90a097c29380230602101c08b817f05a2081462a8bc518963224647857b0c26064c60987770efa214c43985410a7e18ec31c86ad0d6621644498676840b097c2938023080e2d3c1028e9b03261dfc3ee8317070652ca102d4850562149c0118117184a34d40c987a90409309615885270046045c0c9861301120c040bf87770efe1df43d287530fba21cc42183170c76166c429853d040a30925a7c5270046101c08b817f1b1e36443c7888f1bb61dfc6c287dd062e0e342118d868ddf0674203821f01b235cc62f8239011237e4309828a833b2d3c0ce86ef18bd21be29286130326081c3d287768f0b21bc3bb819309d6139c1038785034121be3c187a510dd1bbe3778c0d18ba37e420c8de702520b84632ca15015626fa62ec117181a5214a5846ef981a1bbc1708a7c8ddf521468d94af022d0a2e00f85250ddd06765a7821f01b206745f0828b187a03645fe80890a4e008c6214c5986ee30da145c41b187906760ce828b18aa106c6c8428b833a0a2c20b8c9c8517067462c8c5d18ca)) (q (ReplayFast.packedGroup 6 0x35ec19d8cde996b135c26c8cfb0676383264cc6f709ae1c142ac80b098fb135c26c8da10676338a62bc4d709b239d2629c50709f216e2626c04303a92f666f38c10970b135426c804506d5215e63d8e9b18ad186621884c287bb180c1ea43db8302145468440cb819639bc065949b00ca186428a83db196a31340c0857b10ae0f742038423085e31ec6498c63060e353a42bc0650c320f6c065949b189a215c1eec3dd170a318a42bcc81196a145464983930af6060463e86b718c6109463d83071a210f6e30c83db0196215ca4d8c99241633145ec8c5319512f6663e8cd890af1864065920b18a6019428a949b1c3e215c6988d1f060252dc696840911561f6c4398c870c222f62643d49b1a792f6635b863290af060462980650a2a526ca5b8bd9190e215c6f28deb060e0e4c9dd8869261e352242bc06518a652dc5ec8c870a2a3a2c42b8e790c36089c6ca4c8780ca14f429d8dae90af0e4400e83010af6060442b8853249a1d243ea946b095a22aa5ecc57b03021454643830118fa2f64733840f1a9f184498688aa990f15ec0c085151bca321c6f5830707261adc688c611249931f6180841523de490c455461980ca18646464c5388662e121edc0cb00ca37c41ed8c7d18a62ebc7394c7d89ae136429e853b1c6d314e63e851b02fa135426c8c530aea0d8a63ec777136d314e183938710a51866a438e1d067e18646fb43db98fa0f6c62943dda90e0cfc63443db9a2215ec01a80cb18fa006c032851b02fa135426c8baf06c6357427f84f72526353c29d83db07260e446b1930b1a910f6e18384d709aa13645658ac515920f7419583db25554eee2bd88530c2237f2688c0cb293631f46884df19cde032a63ec0cb1cde01944db877b10d6146c065949b0e121bdc26c86031be23134646857b18fa4b8e1ea8c749be31c2437b860300ca4b8c4db877b10d61ddc00d851b02fa135c26a84d9175e0d941b1802f0aea13fc94993bb0bc251bc5768af515b224a41c98e671be238429ddc7810a3605f47398e1d060e14ec3ba93878c223a7a987cdf71a3e15eca3752e380ca10c44db877f0e96006c26a84d906ca130c017810300ad497e1ea8dde8197032c679920b886202ca74bc6d3098d39fe1ea8e269cdb19bc5604e55824e130a71bce1d0676341a716c64710b1385e2c481d69c0f0cfc1a194871c0d35fe0ba87231a574c3c1794cf39a5633cc631833f00c933ce5018065068231d261ac42f0985032e03280cb190231bc61a8cf31a57521c6344cf3867e318a65ac4d709b214f429d8c49067631a261ac37d09ae135426c94b518f6118ca438c6917020c8c5b840cb8196186621980b2819730d403294b70c320c0428c801d071e032c6958e2d1c86102430883170faa33cc429817d030632d41138d7e99e7135c26c853d0a7633cc19d8e029a57019428c8e17071e00742048d2b0fe20c5a70bc065296e385a065cc350c320194a5b80cb1c2f521c19f8e0c906b1d5c0714807900e0e7a065c0cb1c8630d430c806509e220d26f8c3dd06561cc241ac38f003a146420494c5062d032e61a8619071e0074032851908120c5c3ea8813106a032c6ca822719b21f7c3c0801d1065032e2788c350c3210241c7801d00ca146418b87d51026118c1f283df01961f8401b83550fb621cc26a86390cce19bc5c389f5280603841cc8757104210fa30cc6191bb1321e26b84d90a7a14ec675833b1ba518666fe94b71bca102c01b86f70e0a321c34394871ba606cc675817f005a08846bb8619003608b46544619860a20d404686189b5f135c26c8d0d0676388a6c6c4d709aa497a61acc351a0352dc7334c359c6602cc0328e8b186a10cc6f583790a2e101ca634ccd8c22530a643c4d708b930d600e84331bd52f6626b84d90a7a14ec680833b1c21295e26a849714ad2e7e99085f094af128c5c349b78a36065a41ac463178d0c7e26a84d9251904263088553246d01960848df100ca2e7c9dd8e36821304245018e548213019418f8c3506e60e2c084431f80ca135426c928d1c6e0dbc18f8e7e80cb01946f88835063e39fc05984251cda280c72a84d509b24a3471b8463136d0c7e217831f28cd280e38486f709b250541ea49b789aa13645b883c3170d20d60328df1290e385c61a84d702a6056c26a84d908ae10bc21284331cfe39b4643812d021a20d471b846314ae0c8c530483589aa1364418c3630e7313dc90146198e761ce2059c4d708ad019674b8065080e02ca032c0650042008c6438ccd0c3208b46d746198dee135c382825f01631a1c22e40659d2e148c18b87db10e602c430886391d2e02c403280a307ae0c4433284590c3210da3e1d2e30ced18663088523062e1f6c43987df0eaa135491b863b020626da032ce97016218440328523062e1f6c4398c870f86199431d8619299a39fa3e1ce97016218440328523062e1f6c43986330c32321c3558e7f09aa10c4260461988c61adc084ca031c6d02c60328e970a460c5c3ed88730faa1e943ef80b117b2135c26584d51cda0c3c9478d8d021252dc64341098c261d5429183011086022431d863902d603b430c8209040e127423582b7018e20c441a87b30f861dbca0e8039270d019674b8523062e1f6c43987df0eaa1f543d2830101622f6426b84d5299239b4187928f1b1a060c309920b1cfe) (q (ReplayFast.packedGroup 6 0x1bd417b8abf1fea3f842b78eb89d8b1bd402f82f709ee1bf47fc90110a561b5c7628ac303f20b945448fe30bae2b4c1c883771d6a49fc7f347c38f86139280ac6450c8e2bc454f80d3034e096a762c59f0d723b147f750119ff21bd402f82f70dfa3fac17290110dae2b0a808cfeb05ca1bd417b90149ff31bd402f82f70dfa3fd47f086d71ff22b0c2b78b0504ce275a7fccff90dea0bdc35b8ff30ade5104808823aa883167c2f294711fe14046560862f28813b161728ab28e930e942d542fb8e921e1a02fc6fd0dea1b5c0cc94a500be3b14581405f8dfa1bd436b8199294a097c2f285e300be09f417d827102d23b145828aff153e40442724ec58d7252da02fc5e30bca1bf437a86d70332529412f94b70d722b0c173805f0ade3b1458250018c8e19da7fed4c520020dec7fe54c586ee0e3480750119092191c4fe4ec595fe139442488950cee09b43238a9e80bf1bf437a86d7158607e454485d70bca406c0d9807f1d8a3b0456985ab06fe404202dc05f0006016aa5bc1bd205952d60458730a967088409554a5833206f47fa547183f229e4a35c5d707a9515e07a82aaa02b167c55949db875e1bf437a89db0dae405417b819920563fb4172856f205e2b0c56086bb047618bc814944188622adaa13cabd078e2ad280ac3af033206f48154879912a21e2762d01527f23b1450a82b9151140567fb8a89056a29d27fbc06d03e13b16156815703e139b6425887b0bd5276e8bd852d1fed0ebe1d78e6d13b53ae6580826713a539b62f086f505ee2afc2ac86fd0e061b5c3438b03160239b417286b903323fba736c1991ff219bc7f049db8dea0ebc17b81991fee3fb417289a59fda156437a8703205e1a1c73643af93b617840cc83ae8f0b0e441bb8eb8875f509c567855909ee1bf437a86d70a6a2c0c4d286b9075e510480a837f00fe3b121d7c6fd203e0dc41c590151d8a1e1493f83af28ad509e2ac86fd0dea1b5c29a8b0325fa26967fc86b7284e3fcc2178ae4875f175c1d789a4a4f32b4c55182b51565276e0cc85590a6a06cc7df853d02fe40bc37e86f50dae3fdc27d84f909ee144c13d826d04ee276c93c85e9203a510403f90131d86519c10882211e8e042ca3582a10106492c095946f942a07e450d546b84fe3f1c9fc8e19145618a451652799606509c35d8ae5085e40a24edc5590a6a3efc0bf86fd0dea1b5c7fb84f925fa17a480e9279282a0c64809900d080e0c14016807f1d8600dc9078f4704720064085821b010e276c05a5467a41e08e2a30d1a1238e0de479d527989ee13d41d292bd0bb249e41b35457855a4fe407e8062a88b16ac80954418dfa0e943c28366a85f05dc09554278c5e09ec58053e98d224fa2a0ac3a924a1500605a800900b94fb60448c56a5fb2c0c55693ed056a4bf455f53ed9452500458153dd8a425292693c3711a4d38661828e18a74f05cc9d353c58dfa4f1210bc18b042d307e28b8c1e89df008c2774ca38036328a6c8c7111b2117d61bb85f4a627123c9894cf5803e33d29ddc16f284d4ee638a93ec91531c844544d5d8a8a3572469c16f11a5321e2488c86a73f0074a594d8585ba3612668c01919a14e4e00e9470963f147c58f46b585921ad267bc2d919ed4e46034939ea6e703bc9b95329878a4ca2270c4cd09c14e2e38d88b294af12ac52b4a038ff2280a9c3c65b28814ce615b942ea61f109ca2b530d82da4e42985c16f271522ae18088aa913f060444f488f82fa223a3e9c7230fa54a9603792a4a3ff13548ff528f84ee0b3a926c14b02ae0212827c53b0a7a413a7fdc34106863fea921c90d0786247a084c4130211475e01a857b038d46be2388368a35315142a3870c9c6f12ec71b424b8c8e092a804c043007e07d273ac4e301e20e8271bc3e91be303dc2414de78e061bf431392e49b5f140c27d85729b1b05540a6812c9ac70344a224d5d8b0614a42884d4f8a9a0cda69ec33f06864022696cd2d067e0cf48eb4d2da35e0d0c8d44d238a7a068a684c4d900de059a677c17101bd20a621e882927c1234e248930891a32344469851099d720ec40b4a1182ea05c45084ce38b9e144266fc04d08f20da266cc04303ad32d637a86fd0da932be26a93dc990f03b46434c9982de044a643c16f02292dd60b6939287330dc41cc8b748213007c0844c7d990e390a62bc613040d298e38d817327725092530c4d709aa129c2488b80949b135c26a8a4d14c2123453149fb891e27ea603c01f180d1e3e38d933886770cec19f840718ae007c28d8c130676135c0c9878f0ef21cdc28d8ce309b2158c1a085db24bd315e6098c571952106c66c4c5798ae106c0d78d0c98af06bc6754c13880e0c625c2d4931a450cee64c85031b5e0ceca438b848677135c26a86110c2632d4947833a970b3424657817d1b5e145c64c85050a06140427f8ce30ab233bc63e80cb19e6315c6c68b85196a380c18388530b02348c0218017010e024c609833a98fb34246578daf0a2e028c00f8cdf18fa19bc0c982370efa52444398cfb1969344600f819299df220c3bb8cef0a2e326427a81930046374c0d98c7d0cde518431c4d09835e33ba67dc4130c71304ea4d8e03060a010c3d2818310a608242ba8c128677135c26c833a99c714ec29e8537193332649498cde89df139c277855d28a1337e0d98cee8677) (ReplayFast.packedGroup 6 0xc40c68329037e1bd475c88bf2029457e02080451a12199c1d948bf917e15fc4ea81a71e8940564e28abd158205cc38f83cf0ac213947efc8490fda3b161a383110a691fae8af8ef91dda0ddc778432980621bd475c81b50ab21bf437a85bd0e060ca40fc87210fd62bf44e88a8302e2099c2eb8ad7078a3b147f680e305621d6c3ae86d710f6226c57f85eb0d7219e2762c0c1018e096c54c47eb8e4207e40da85590e060f3c3f58ec513aa4de406080c704b62a72762c175079e1c8437e86f50b7a1c0c3e184e51d8a212442582b1112a21ec36b86790bd61ae480a8a888fd706d42ac82e50fd63f7c4ea47eb836a156438182670afe175c3f5432982fa13f427d8513120a271455e8ac102e61c7c1e7927309ca2a34424825b0eb21fb406080d3240203741a28ab9005e007c688832914c652d43bb52fd8dae4bf2942d28508bd537655e94db83f22a0aa6cc69510b1535e53b8267137d22fe13388bea9ab150c19754d386ee2282a68c10101f2100aa66c26d151953262898190a98f10bc90784251f5a022c8ed54c5885e46aaa5bd2731535529613b8abea8f7077482c547581a6096aa36c4250631511e38c88b2a88b39a43bb541fa8da1dea6bec5431af9502637a82791d7107a600d81e929254e3600d81e900b54df61938730a6b30efc56741378d1e216a072c6fd0dea1b5a070c0e5026e0382968c13d0225493e20d8cf0a4330f3c5ad5013887211727ded2a11f79404622f845d08461142802c0f9002d3ff614c82369fdf1c74a3a4fed8e3a4dc27f3d167228a17848a14fbd9fce02127d0c101055d3e7e7fe9013200a0dd48144b6196c20f0c5b34ca180e2507a494c71d02e23ef2492c157296e07c2333c4490671183e2f0918e80bf017c2aec5e90bca3eca02fcfa10bc23e7a018c05f033200c490c86f50aba3ae455f455d85621c0c44c8b010aba06d44e9871d02e2099c17787cb0eb24b422aec899160206fc4e9819b0e3a0b4c49289290562144c2de817104ce0bbc7f68ca11fd61f2c3e4855d0eb21ecc3cb80e32022050c54281eb0af63fbc33388590d5a183c92785a2a43300c402f827705622afc13d8b0113a61c7412f817105de1f2c3ac80e3018e09b454d520782e20f0c762501d8e3640360b984e49f8f0efca384fbf818e4de20d1d2070345333e9e588aa8afb333c2f2857c999f40ac2f4901c90eb10bc18c48559fea27423c8c3a9066d1a4e020811b00c515f62f0901a80631bd40188eb90af9178e0ee8a728afb00c40cc805f0e0622643c885590bc61a4c0da89d50afe175c2be85e5138a1fae13189c91382096c06080d3139a19143f54803a71a200a2bec719205e3efc334857c8aff27140fc89be8afb40bc29590050ab2175c2be833d258640322bec5d703b605fc1808cd3199e144c2de901d0bd6505443a900d10b2150c016860f0346482442a857f0afa51147e346938a563fb47f185e51fd201fca048eb48bc71e442ac88990562178c34985e5036a1c0c7ef826704ca2a3412d80d308b91fae1919323087e20843f54fdf8b7a1c0c5608785243209842eb8ff7068a2a7456d81c10fd6095c3dd87ff0406082c1d08aaf027e0a3a349c8990a56156428984f5200a333c669902f036a3efc3498fdf20191a4e0bf83010b7a1c0c19e8543005a486438c826704ca19a42f581a5151a21d490482570416216455086930c1e215290cc70315821e1413085d7153a2b6c12d832301a62bba7efc70306721124961825b0bae34843c2ccc71581178e2958fed1fc617947f481b5282a3ee47f28543005a178c27b84f50bb20e9403f87851f8b2acc3c4c1f914f1178e7f685e51fd2178c7f781db03461e243c387dd0f4201fc0fd8eb502e20bbc1c887cb24764d627ded41d134b511c177479191321e4245fcac103f2098454381a715391e4645f81bf0f2227544d281a7138a3d1613189c08f2314d40df89a5241e1e424d2c535117e13d40d689a50bca178480d941508ba117c665c4250ddd269690c902f134a19bc663c1f9150d1e4629a88bf037e144c0ed81a703da331c2f285e1203640b47a28fc500fe3b0400c803523ae1e4c3c8878d0e9621cc3cf949300ae07ec2cf80ab04ce18f2663d219205e2694337947a917f3fb42f08fea91331bd4381856f0d0d201e22281668aef4df4272403184ee017c0cc81bd006102be5608033951a49cc55e4031856208aca52821d0b7a331c8158ccb1e8a3f7c2f281830112406c13d826d0aee271445f89c103f226fc2eb89c90366505403f8fbd20163b0401682450a8600640d187890ea61d2c39e80af18d600cc018816d100d15de81585e5203640b430985350622178c6658cc704be144c2de81b3282a3ef4805802d0606150c2bb889902e20bbc3e587ed068d22665468647068e19dc3f788988aef060c2f18ac1153a07e40b882ef048e068c3e48859241215dc42a54b7853a012c9bb54a584f615842f3825f158209b454e89d528eb031c9b8c17126e127f617789fd0f9551c60b88ec4a88305d43e1541f808607c2a05d30309c94b4607180c1018e096c54d50118336069ca0f4ff9a81609627fac1751d893f9e03785d89fc34bdc93687d29d8b1c8c9a187d29d7305ec17e49db8d2a4b421d7c0990809017e37a83af13b6017c17b86fd03323b1455f8eb905ca1b5ca3a8fee9d73))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac2e585cd0bb613f427d851309ea1c2c38180330c0a14c429782e70272097c19b81bf2a2a0bac0d681910cde49a43bd806b0f4211749db820101a6099c80889d1137a473a173c2e715ae0ef456642e78792550209cc0310ada00cc302852f0a621c442e585cd0bb6144c27a85bd066e545417581910c5e1dec3d08201073e09b442a82b105ce0ad415c86af0f22274456b8c0702711e4616984cd09ca1e444228e2d1381301e27b870b0dfa2aac51393b727f222ee03581d48f230ca49d380c3180d0e7e8a1912f067e448a175cd2d2a7500cea8c80310ada1c442e585cd09fa13ec28984f50b7a1c0c1dd87910066097c0cc81bf0336020c17581ad1b8649a2175c71105ca099c17589bf1392271c4e888bb00d213942528e75108a4fac19287970ffe1a4434581eb1c320e7a6e1c5cb0b9a1c2c2de89c5156a29dc55e8ab300d205cc27284a51cea211419187ff15724e4406988af157500ce2de85130062176c2e685cb2a320eec3c880330bf215b46e14fdf8116301a6e1c19909ea5522019c711138a2ad453b8901120a080455e8ab3006601a43ce817309ca129411e8e750f06370c4228847064e0c9437486410f2e22240d288530d7a15ec0f54791806254641dd85f90ada1c442e587910cde553413382eb1fbe2742aa6c9c5157a05cc7efc4e503323f7a3c8c4f50f220664aa4d5490a691e46332845d08be0eec27a87030066066406985350f22552e212845090ab2154a388fef153155261dd86650e06117c22e8425241e10bc03f833708a203046c69549139227444d782b929bd55261948fed2a8f0ae45134033806627128bfcd2d233e0d048bf413982722baaaa2cab5077a2acaaa1c0a3189a04aaaa0c3c3158954fe1f486eeaa7b1e7c3bc553b8a5e17e48c8553982e6364431786e9277154de53b826728e20ac415a82b914ea285407a82ab0406082ca7d8a72aa6b29dc133947105620392a99ca87113309ec44c553185623f82a97c4bd26ad54b614c81d2aa571c6c2725529a606137aa93c20b24795496069825ca117121c21184c8a0b7422c0ee905aaa47033421e552199424dda45fd289261100c601888bf2a3f4ffc2db551d867a400aa8dc3cf29c5546637a94e0aa2f031c38c9273282617a43ae889b20014dee1e78e6c904f031c83b43a1a6f60e82402c0c7065104e619194f32a26209c09c88050741545669e901aa79305dc68448bf917e2afc9e48030aa270324a799511a4b2038aa84c33f1f294f2629486f50e06274ca848b010d0e09d412f8a9b018e2bec9e48328aa13274c57d82670e3a14c49e49508aa1f2c0c514950d89520ae47f05509a74e51c493980a30562542454d550b897e1b62a84c26d0475541e3379402a76f05dc9db8084aa0b0f1c736c1731cd95406131900090570c4c1a3475f818e0c8c327843f104e20ac402875f265204e407154ff834e09b40df5083a1060cfc83f48bf806214a42cb94ff03f2540c45f950128d62a0aa80c0310a521c0c37a95010d0e097c13a859729fe07e4a8188bf0e4251ac2bf8fbf14e5540601885970a5253fc0fc9503117e16f4a359500aa071f0c54185d7078a2b5a45fc0310a521bd438188bf234b09ec3434e699a5a464269ecd3d1ffd22fe01885970a5253fc390852f0a6216f4a8085d71cd227545088afd15b639b4a7688450ffe22fc9bc8143018e0e8454e833f04da448a45fc25f117e06fa734c4f50b7a00c42cb852929fe54042eb83370a62144c2cb85bd2a02175ca8181f92a0a27442b08267203646948a18191064a0c9c0d987771cd2415aa82c5bd29ed540ea7b8ad6aa035374a7b8784a9ff1bd42de8703157a271438f83cf02e639b42b08ac10d0e09d412f8fbf151953ce06494f2a9fb082c6c754fb818e092aa7cc203049553de2b081751cd953d62538b94a66f1c8c99b87d2a9df1c6ca7749a582e22692a79c3230c8a10faa78c7c90fa553be0b993d6a9db1c7c27254eb8e3e13729dbc4fd09f64edaa74ca1705662a2aa73ca9915220f1c7fa54478ac2511aa72c9c5137e07e44e954e38ac239b2a70c2771d7124964928166a9bf0f0c7fa54cd80460c5aa5ac097046d519e04780d49d8b191c13286769cdb1c7c73684e48f870f341e38ec51f8900c63e1827b00610ca6391937880630ca44e987c304ee2afc580871d02e206f412f8031031a52d454d80c726e2038c15887570f62092c29a820328cd52d613687c38652226458087c315f64f261e48ace8f870ca401889d30dea3ae455f87c315f5457e04d8166a02b01bc8af47c38e3a099c0c69471274e0ac4051823a86530ca401887c320293b162eb8ac48f8709ec9e485d723e21c8412f8ec513aa27442b081750f86191c13689c09d8b1c840de825f02e23b1457e856104da2a64a0ac647018e48aa762c1710e42097c0c6907709ca031c42487ed1d8a15841368a9ca79307e4171857f0f0a2a0c1e7927304da29ca80ac32904be405413e8275138a2a340638abd20ef1c7c1e79378a02b0ca413b89c515822af41e7927329990ca644c803106521bd475c90151fce01fc7f3941522ce06340df8703296a07e439090770ac22a1c4ea8afd034e4de40638a9ca0ef13dc28991531dee065c00d87770efe1e2c3a591d718d641dc89e81ed279152d64e28ac1157a500c060845f08ba11442128534a02b) (ReplayFast.packedGroup 6 0x24ac95b955f26b2114c57689d315f617349f38abf02e2175c56c87230786139442488252a2e4d9454d53598b9a2bec2e689d30b9a2c04493892b256e175c56c8173296e2bb4a998a9b04ca19e442493592a5552de2e68b010bae2b642e885d50e0652daaafc75b2ac6115c2e693e7157e175c381955f13a62a6c063826127ce2afc4e98ad915f61c8c9ac9378aac7558c22d556982ea55a2ab1c5cd0eb6274c2e6875b006617442ea85d70e062bec5808ad9296f558c1e194b6aad31c8c13184e50cf22122ab3c2130555558651482b91605555e388862f0ce554ce2e6892712564adc381875eaa07128c05584df29ef4c0406e54e78022018a6f8c3ef1be14c966b18016a64703d46c7489ba64a229a3afc26d2aad1d6e0ed803316a6540c9918abd13a2226c2ea85d12a92175c56b87030eb62bacab08a9904c21d7a3adc1710e42248c48f85d70dfa1bd42de87032abe358c54c80c704c2005c9b880e305621d6c43d91a50ab206d42f58ff70b2e072c36b8aab056a2bfa44dc9d115fa15842ea87210bae1744381817104ce226cab1922d15d5226e13381710e422a64063955911361d74071532383b62d4ca8185d729ce53dc4e2817529da21243f68825264627249b289cd08a6272c8d285592a660d1a991c17529da21243f685d70dea1c0cab389c91382273413a93230ab21a1aaabc1a72aad559eaaf89c0a9ef539c38f81db16a6540c01994f7018e559c38180330bae17542e885cd16a6076ca81871f0dc6539c0b994ed10922094a7b95690a1a2ad49b28ab91ac655ac50d8177002e01841ea92a0aad705cca768849104a4d9455c80c70eb2114c55b80ab01b955a60638511120e559e1309378a9ef05cca7688490fda1b8c03685d70e0653dc95b95171522559c54a93230ab24692ab3c17329da21243f686e3256e545c8d2855908a60d1c5498313151d545e3819560a9ef004447d81a704ea4ddc1058256a9cf1c7c0ed8b532a0617442ea85d700661c0ca8b817529da21243f6889529ce53dcaac89d4a9ef2704ab189c913aa27342b09322a9cf076c5a995032a2e1c7c2eb94f728fa3efca7355658dfa1c0c1f58626aab31584a8054f78066175c2ea85d10e06558c22e54e782ea53b442488950dfa1bd42de947d153a539c2b094f7056219d42cb86b92ab1545e5a989c500662d4c56085d7156a17540ed95030ba21c0c0b9952b10922094a798ab92ac651f4a8b5563834e034c19b825d2aaa1bbaab0c1a704ea555aaafc1a704ea51d2aaec3ef08fd556ea978af6aab31b5c54f5557841e095a8d2c6f50e064692a3ecd2128f9545ea8b8a8caaab062c18786250a21554e16482f6aaa322f44608510aa9f24b44978510aa9b24344878510aa93247c4918510922724444898510aa87083c12c46798c9e033437e8703104a1ecc33c530382e602ac98191deaa83127c567553b8d2a03bc2355535877a2b3aa99c313138d54c61f5845e8dc706240c38ff68cf310f49f083d70406189a33ac6790dc619d273ac7151ce951c62528ab2a78f0ad4348862f0d7d4cd670c81ea9ceb129426e4801893e128c50e4421893e1284569434d8786287a019c34d006600c42e585cd0dfa1bd44eb89bf139216bc21089d11bc2271c36a8489097212fc4e789af27220d2c0b788010ffe20bc4229335112d10861a680310066275c2d789cb27fe27142b689c72a6a27421a6c03128e216bc2b68605077639d42e585cd0dfa1bd4a99834d2a621b5c36a82b1091212e49e38ad71a5a108456d53c7856254ec16193c6aa7705c43918d2d09c610844228ad12a822bdaa9ac49f08be108637e86f50e061082a98c89908bd108634386d704be54c21a6c0310b5e172c2ed85130dfa1bd455a8201157a2acc3ce8173069a2adc36a8489097254ec26f434d82e6241448086fd0b7a127c18984df1092211440f87ff27224dac9ce8abb064a0d241a6952f10a6286c055841d0c221082a99ca832a6a54caa9dd53b157555063ff9390aa7f2af455a8ab3157605cca95953b81e24e42603cc07083951c601885cd0066172c544889915e32b4c56e83bd15e139d69f393ff006600c42e58e7516ee2e9c1de8b9296ef0f241e18b769ceb39d401980310b962bc6578845ea78f2b5c5668aab15e64eae9b993ab27212bc637e85bd0e062b4c5828aff15ba1c6c0b984e51092211441287ff29e64e449b5939d15e22be4190834907d24ede243815508a139d601885cd00664ffc54443a180d203341d04de187920f0c4f742918d220a426e1d3c70d8134b6133947087430c8c32783a09423108c243485588ba1e46a9f845e806700cc6968899006200cc2e588550ada181417395190a5e14c42cb85cd09ee144c27a86fd0b7a2b045438adb15fa2844568871700d213942528849108a211c19b87590f2e1ffc44495150f224e740c8839f037e1ddc172819b0f161b0495381ea90ab00cc01885cb0b9a17eca8c88551a5b22644ea4c0787ae1bba42ac899077613f427d84f709ea1c2c37e85bd0e062b045438adb15fa2b44508871700d212942728e751092211419181990eb21ffc577939115ee1e440df8083035a49a406988ae8f23097c1369207153a0ac415a82b9018e2abc5158cef27f203d40bb95428d5f1c549bc42eb8d56378424c84a515e504e64e483bd138d00ce018856d0cca)) (q (ReplayFast.packedGroup 6 0x176ca3780330dfa1bd4005803b097e52a201dc75b0d16555ca6e87c327ad002ea3785db006655b43ad868b2a6653742ed946f0f8605dc019870b0dfa555c96284a100163f1418e859f062646648c78c5509820e9422b8d09088a121a005c75b0d1653740b9946f0f861c7c27295332aae194460380ad014e028c0e184a1108e222442287ff0f2e05dc26685bd04d24ca416b826114ee24044828ab500d24dac9ce8741064e0c9401d80e700161af4a9c86912892192c12181eb050e071492a877484d31d6c34594dd02e651bc3e1871f09ca54ccaab8651180e02b405384a1084209ec4238889108a1ffc42487ed0cca1bf4ab595390d2209a415a93eb0d82106c2f0834684d31c0cab8823d0b7a29dc4838901120a09a455a92690f724dac017937c980f070c3ad868b29ba05cc3e1871f29ee139222dc75901b90a5e28485d8838719443ad868b29ba54ccaab84a1084209ec0b9946f0f861c7c27288450f76212440f84cd0cca00cc38586fd0e121bd43818143018204f406380c90186031406b932908b655c4ab5825904b654e4101820f0a9e1a4414b93d503020b9453b8907120a09a40e185110f72173c3988d4f062a301a328c75b0d1653743e1871f0ca23efc99446bd8dfa0b049fc956f025519463ad868b2aae545ca6e953302e61f0c38f84e526f21d6c34594dd099a1c7c2de88450dfa51bcab5953928921a44381842104f655c411e80ad014e12844238889105a1ffc3dd87c302e61994019870b0e121bd40a180c1027a0324062825904b64f5422d8203041e153c15a829714ee241c4808905038a070c288800b0b9e1fec55a833726d64e74377832507ae1944235862b06b2167c35e55178eb61a2ca6e87c30e3e4e9aa37c75b0d1653743ad868b28de05cc38f85db084200cc37a85bd0e0609ec34387c30ab213947368849108e165c3f687632a2e555caaf8cb505620b0c24495391f8a03ac08a8391068d545e3ad868b27af16f421087030dea09ec34385591cda167c7e24ff9818e0372345d40908431d6ca8c878529ba05cc2ed8421006652dc7e285bd08be1a2caab859f2a351a2e37e86f5097e1b52210c75b2a321e1421086fd0e061a2c12f8d21041e48f422d862707ae1f0c531468b8eb65464a3787850e321084381868b265209b41078ff904b254cc06093029b2305cc6c844218eb61084a8c878528fa4ca434594dc95032a040fc8aba8d171d6c2ed80330dfa1bd4345955727ae51bc1669516a7af1d6c34595570bb600ccaaf82b1058654e40758fc502e6031c16b8719079a129c9eb8d2d2466078453b468b82e6133432380c705ae1c643ad86fd0b7a1f0ca95940b27ae2124422817f0f662254a248859049654dc339868b0d1a02240fc819f0c5a24144ec54d98ac219da994ca7303f22a32962c5830b6529ee03494f329164ca233ac1f914f51086962875b0cea1e1421085db00665364aab956d859a557aa6cc75b0dfa55aca9c94dd02e61c643e184e510921ecc42284cd0b7a54dca2494d90c8a116aab5c0f50582082c15554d983f2241c381875b04da55c4a6e87c300661c2c37e87090dea38dca3a854f0a22173ca9f54a9a96e1b52962c75b0cea51bc0b587850e32176c21080330dfa1bd42de94dd099a09b47fc826714ee241c16c92c52aae557c16195392952116c322956b0daa122425c94d9261152a6483875b14ee1c0cab894dd00661c2c37e87090dea51d4ab5854f0daa144425c85cf1f8a0f34a9f52c58e061d6c1369571099a1c64019870b0dfa1c2437a85bd09524c2442287bb2ada48f412b825908b6153c0aa86450a2251242c682af2a713fe60b5875b1ff2555c3ad85db04da133438c80330b7a557c15882c32a720b54962845b0c8a52a424484b926123f84a6cc84529b22aeaa54c5db006652a2ab8c1870316095a962c0330bb6557c15887190dfa1bd491e82032ad61b5424484b926123f849628844aad716f4ab54ff98eb609b40b587190e0612a49848849108a1d643dd956d1ff155be2c68c4caadb080c10593392a7155ae2cb951aaabf1bf437a9516a95352dc65a52d182d64c2442488470eb21d8c96880de94ff1bf437a94a888b729fc0fc8ab88843116c3ad84210cea5372aabcac303f22a22a9ccaa103f229d2962c7bb24ce2aea36dc5450ae519d637a936488431d6c019870b0dfa1c2437a85bd0e061c7c0b993650f0a54ccaaf946f0f86139442288470ffe22241369475247a061c2a7820b041a19d41338a77120e2a8428885cf0b162ad49b583210dde100ca978fc5158610842cf862f0d221af233ac75b28de1f0c10186f50e161c2437e854f030e05cc38f84e5108e222442287bb1092225401986db05624b1438f862f0942555c33a86e90bc21af2962c6f50e161c2437e854f030e1d6c019953903f2241c9628ac2aa731bd438587090dfa153c0c388f7258a2a2236dcff52a72241c5508ac30a22499c35a86db097a2aeaab1c1f91429557e3ad86f526ca54cc0b9871f00661c2c37e87090e06128c05591df108a211c3dd876304da51d491e81870a9e080c105955f03f2241c55085112672160c56180eb02260ac436b555f94ea4bd453b553394fa07e455b55178dae52de2c185b4a6cb09ac75c4ce38ba6338a9acc0ab23be212442387590ec6326409e80dc8eb700cc2e6875b124e) (q (ReplayFast.packedGroup 6 0xb0c10986d7038a4b9c2fc8c4d249902b657e8ac10e4605cc266892d125e4b9438184a9015a4c24a86885104be51f4aa1820f0182379c3b783ef01da2bda056cafd09522b0415c872302e64d6457340a7aa32002c3ad80330dfa1bd405380ad15f62af4541891f1246172c38e826702e24b9456b80e7144e117c25f86d9159a0ac416282ef15561f3c3e487c70f7604dc57983ef23fd04de1a580ef0d2a499c0cf846e81cf172c56b806902e2099c38e82d30dfa1bd407381371532031c12186d905620b0c1778aab0f9e03ac67b4243959a172c56b84d31246247c24484b915e603b41a5876d0ed620bc3d984690496067e1eb82031bcd04de48f892325ca2b342e58ad70e0609b410795432aca379c0aa8aeb07ae0fbc6c7942515e62aac411849b105e4dca073c5cb15ae134c57180ab026e2a6406380df0eae1ec43a0824b01ce03ac1018d8f155504de48f892325ca1c0c136820f2a86379c91e80c107ae2bac06f9259284902b605386fd0dea02b41668107aa16117a074c30f06161bbc48b40ad82e6029ca8c800b0eb600cc074947d033e090c2e580ad020e04dc50b8a1f143a031c1df95692a560a1c51141378c1a101c2e5871b02e61aac3ad86fd0dea04dc15882b30db2122425c9309109221143ac87b3112a1ffc14180c70c8e400406f824b0ce6145c0448209242e18ea141ca7315222a3c54b8269877e4e42083c5c90b96171c169954d0c96031c13492e511ea23749218069020d09a616988f711c2242c03483bf020d02b62e582d30e3605cc26686fd0dea09a417582b10db2122498484c3109221443d98325015a286450b8a15143e031c125806905061dba056c2b3151602b4553432584264f0a134c5c90b8e244c32580c72606238446e92e484870b4c0b984cd00161d6c0198a8514522a6c063955f05620b0c3e98929155a1f240f080eb0e81067e38d8173157e286c121826910922acc253930881d3002c3ad80330dfa1bd4381950f033e03a42e58325069a083c313932905621b6421594f0869b17242e585c704ce0b4caa692e5061e0c2c47b88e112161bbc03483bf122e032408343258e3605cc37e86f50e060bac15887c3064a083c36c862709120f5c98484c310920fd4412942515be2aa497a8a22864b17242e3891325ca238497a88fe85d7172c1338fe110022b547e38ac681d3099c00580331452557c15880e8833f1c6c37e870314ee2afc4838a1b25ca083c31383d705d62adc0cf91df04be212491e8825284a2ae2175c5cb156a0fbc1e1953e833f286c37e86f5156e02ac98184a301924b4455c82b107ea130c36c41378ca234b2074c3271fc1029ea8c800b0eb600cc2de8703014e2bec55e891f12462bfc2e5871d04ce05c49728ad709a603a44828aab056a0bbc3e494490c8e191454c8aeb04da034caa140e989a6183455e817104ce1c741698aff1506247449085bd144e0ae417787cb0f9e1f243d988950f2e04dc54c80c70c8e24a41258cf7289221640cf80e90d1a27643168672826f01a437e85bd0e0609b4107954304ae03040aa819b19ee07ac07581c1055e2aaa053d519001600cc37e817308be04dc1338d21157e2b0c9eb956b014d04de22f951900161d6c192813702ee02f42bf94dd0b962bc43ad8177017a15fc019800b069a1c6c26685bd144a0bac47d86bd11fd289638d84cd11f223f435ec647056a301a175c00b0eb605dc05e857f29ba172c019834d25ca0bac15a8a8b05ce031c0b995692a562aa4143c287109115fe07a86bc869b1c6c0b98abf158609a4a38857e85d71bf49728fe105d612246f84137864a117ca8c800b0eb600cc9be85cb026e2a7c5618a2d15122b7416b80c700d251ba09bc71b099a16f41a682d32a1a285c47088dd018e191c97281370406084c12593e9143104de46e88e125ca16f4ab28de714460fbc33c813714490d3638d8173143609a4254857e864b117ca8c800b00661bf41a680bd2ad653742e385cb0b9253e45618325265209b410782b1046953e6381950f0dfa55ac38d8173099a00cc2de80a729f20c3c18588ff0dde0ad448b87d30c8a51243e4550f84da55c2a7cc6fd017a00cc38192e5041e189c1f782eb056253c6136823485d70bac7f040a78e3613342de8903120e51c455092e52612083c4229565014d537655f8b03155a0ad47f094a9894a2b3a578caf115110d3622f951900161d6c019870326fa171c2e585c9069a2b0c5168a8915ba0c9413682d300d2550c060946f85ce041a1a6c5cb00661bf438193d72a1a238446e92e5041e55943138a2307ae0d3453153d78e3605cc37e87031206241c50d92e50952083c98495650c4e212455c83d7104a50929bed50f157d4ca61738d2c9f8b0ad45454c07a89253c2482c0f505820712480d50d142d029e0538ab88f87171c37e820b038a0aa43dcc0fd03a91a2e4e384a7077e138c42287ff27224e744e783490ceb12e4aae46518b960b9a325c8fb11f24b922bfc849261110860ae8084864f129c5674325926224cc28842878f6653e4ab241078e3605cc266952b1fea502c42281070e8109a63d98903120e2a3497280c70cf2092c55c82032ac9090e55b80ad151907162e386fd05560ab40c5821303aa004497241c395ca2a6c056c0c72605002e3ad9519001615fa053c645289100ee33a8ab48017) (ReplayFast.packedGroup 6 0xad415c8a4096af2d5c1598a6c87db117c1f6845ca6171c849b852fd8d1e03b424e846aa4e34c2c9389384955303ec55442d18a860b424b2c96511b14ba61bc9138a5a30eec30252b38b160e941b144db8e161c242c681d909b6011c0b3529189721b52456c62f09424faa04ed2b3013a22b41c9838f230d499e22280d4a4b300b40d252458862117a372c4ad0dc9481e3889290a3f7167c360468b8d164e128efc5e90bca47b27e3c2671f8d208e41181be980f301c00b517f813e100a356c647200919c642c86ad0ce11f0e10587c3055527f6323826313f9457e01694d4a00b1c74a204fef85721a32734c2fd029a096a728c5e9271524be49783c3079225a2716c6fd0e064eda6f8c5cb0e064c94972420f84da083a6f3c0a704c623124b2c96504c22562168c02d05a12d1e5ae8a53168e2cc41598fee9b8712a46e14d2d81ea52cc1554cf78472301e3858709012e457a5cad1531dee0e448944b7d81fa40125b5c72105dd136e02584da8aef15dc1a24b458316026c00b429786160a5a522ca45168a0adc5b54b4989222d6251ecb4914aa0ad451e4b49aa1a0acc5a44b618dfa121c5b08401146608e25b0c6fd0dea12e436c465185aa1942594c0c704912bde8b785e122d92bc62cf931295532aa42434297861a0a5c56fc06f07652b5638d871d16cd27f638e89fc955312141f884c887f70fec3134a97879e0f2c58c81f916b5299e253848d14cd26c60ba816f02e626c226dc58d03b10bae1e483cf09b6294c5ca89f905d62df2512c54d0665276e93386790f7d107622e870308a2107418792e493b327a40b58a4492e7509c5b049498a521b6a497c96f077a25ea492c4af093a2e1a1f9c6fd0e06143431383f3002d0a5e281829690471c2c37e87090dea208a490c70b0e122476020803f02cd244e385870903da07bc49249058e161c2423788bb248923262c681d4917f012c0b348238a9e06b2400c3f508a11f4e1058d8f0f87055412c476f8b8e16e20e2c5c703a60754161804b03891dae031875b801a02fa39fc177249a04b235ec2131f411ac638884a526111a3613384a71fc110860a6842081cf099c073468ba3f61b0233ac0c104b9194626689db11a5192e24880ed246515fe25488bf277511be2c681d288d3394433b428f82de03aca769271051d1076a98845087df03247f64359a4e62ca21a6c5cd28d50c96160832485d74c0c09e82ea864b084ca2b42eb81564ba2053c8c904ca2522005c0a700160a1e13d857105071c0c37a8686841f1c0c91e80d31a9e555422841c3a602137a005c75b00162a14053803313a6070c1418afb1256249c2e985cf0a224f9c55f8a8505b216f42668723041e2a6c130845315da193c33c885b0f9621243e992f705621ac4aaf8b02841f24ac49385d30b9e144437a870304ea1a1c37e8703041e095c31381b1084e08da141d3e7157e2bec56c81710b7a1c8c078845315d9070e00589d30eb600cc1418abf050e2bec54d8261018e2b940b886fd0dea1c8c0e18a2902ee2b3ca5b849f07923f84a0582b1014615fc97e428780160a0c55f875b014e00cc57d89d3050e115a078c3c3064603c4272428784ea24ac493870b0dfa1c2437a870301a651d42a782870b9e550c28842878dea1c2c38486fd0e0609d4a3a854f033648f4069872315ca05c44958927150a16f456c8d4f0bb24a0403483c30dde15d428384e507ae027c42488450806207c3cb87ff03d64e7414388af002d0a1e01e8461029605dc2428a2909124bd405592a7083a1e4c189873f06b10a0ea0480a681e303c49b5424ba2fe39a2121d391157502b653b8ab5015a55149ce419f83ba29e2073c0c90e3a0ae49b840ad956a2acc1a58aba814f002c3ad80330dfa1bd42de9519014e274c4df88bd118227544e889c50b964b940ba89c9015a039c4d782430e36133416c89d70786139442287ff26d60c8419189cd07d638dc37789cf13821a3c71640e78b9627244e281750e3622f446092e50dfa039c34589d681cf27140ba871b117a2304972870309525434984825f04c621244e08825041e550cab2819e815b172c4e489d1138a05d44ea89bf0dfa272c05680e713ae271c24f83bf09c221143ff939d27220d24a9789ce81cf27140ba871b094213844238889278e24144e140ad9396172c4e4806913a21c6c45e88c125ca271438189af23be128c4248825015a275c0738fe104be098c4e0820f2a8648f40cfcde7018227341eb942281cf26bc37e86f505620acc36c89c3064a130a056c71b23be211c44488450f2e128c4e286fd0b7a1c0ca8693c704be098c4e182131382095c12c819b02aa07ac0e082ae814f5464005875b00661bf437a80a716022bf40568a2b01ce067c121c4bf25d5067e2e58adb125a24bc9728ac10e062c1448280bd155e0ad4903825f28fa083c12b8137835e08da073c0ad1456172c56d8afd15821c8c0b98a870dfa2b9c073897309ca2b4442287ff273a4e441a4955a81cf172c56d8ac10e4605cc496892f25ca1c0c58284a1261221244128905155e0ad47f0825f28fa550c10780c101a6379c57783d7064610ea056ca870b962b6c0348afd15821c8c0b9892d125e4b9416c86fd015a2c140738ad1094e0efc98488450ffe4e749c883490cea2bda073c92d125e4b942e38afd0dfa1bd457392f5155e)))) (q (q (ReplayFast.packedGroup 6 0x379c8f892d90cf114d686190cf067a438a23ac4571002130a20ec1990a690a5e37a94e100621bf4178827b1132469453f86d50ab215140dd81b5052e01fc03d83d501060e941d4841d097210c411b818b0016173c53f86fd0dea1b5c161846f0daa1224158827b0e0646942ac88990b7a349496c8923144e4e2c490441d8e161c243818457098611d44038e2c852f1bf437a86d705860ac436a8a7f19ee114c25c8431067208dc101800b052e122438185bd1a4a1d8496c8053144e108412d8a6f09124b6449091f1083933de2de870308ae51d400584891a4a4b645138a6f1a562bea537d0a119ee26ea3e3c371070642e22f8d1f12a6a2b622f6d0bb21ca3f3c93e90dd081e33c2178cf4500161bd4a7080310dfa1bd42de870308be1b5c36a82b10586122425c85f105e24b6451387cf0f9a2bf457d87670f8e21ec38e856114de17b25b6cb6d16af42ec863833f21c126c65ab89b09e8b083c22f4ee9a8fa27126f3d3bb079648626e5caa102de4dd2692c48913623492490c48925b216f42618453086208dc0c5820319c6248467b8d2b87962b32692cabd157e1c7c984884b10f60f3c2f9476196ae4b645138aab01d61d8267bc72125a64d1a5bac49116f1248e96c892296ab061400b447582aa115c261847508a11d8664b81150dc21c843b0926516a92d86a3e8f4513a92d1e16182ac9683117c4ecd54b08b91e3e1cf83430682447a2f8c2b105860b344d88abd15822afc38c9309108a212c416887b0d6a2acc5508abb079a1a543c789d90be129be5668af315561a545ba89d986fe225a4d8c9b113b128e61598aa293db02641ff49eba65228a24efc00f00c5276ea76856125a925962b085f285e32d5c51c871d05e1029e05389648f7f3e942078f908cf326ec5d98a6b16822d545db867901d61a543df829492cf03b42488c98924326ec5d98b4116aa276c5db441d93762ecc5d183232139041e292810d021100c62c181070b9a0d6401885b5059a05dc03686e30bae173437e86f509f61b641ea92a100c2049467b801686b306642da434d8e420bca175c45108b900c608385830b9a16d429494ff0a5e22642898031069a175c37a94e10b2e16f41ea835914de2d5c38e89df05e627b43e7884d05d607b40d990a1083a0f345a342eb8b06041c2e685b51132175c37a94e1006214a4a7f85970b7a0d645ab8a6f13be27b429782eb037d208e772866f1dd1107676a906303d23f22053cde704ce029a1a6c41d069a041a306c7210be1107608385cd0dea53842c1807d0b6a175c2e685970b7a066444c85290016018ca7f8ca112420d640d980c114de2d5c38e89df05e642844f687cb027207163ac9412820f071410781070bee469422f420f859a1bf437a950a838b041c2fb91a5001616bc2fc85cb0b921bd4a70858324060cdc0e28421041e0ac436985cb083a003c6d4836704be372c4b1896d29be259a107c6fd0dea1c0c80886d8838b041c2e585c90b5e17dc8d2800b038a1bd4a70858300fa539c031800d001e248497289eb0c1a117c5b0845d2aca083c111882296c309b410e956501a91836a7385af00c6003c972860d0b06172c93f85c90bee46942fc86ab16c2413c692954502724a8c90183371a554a8e85990a504ce4b7a827c4070b96172419b920303662db483390e521c2434c0c085810a2e18ec827830525452d8637e86f529ce16bc031800f25ca1b6402085830b9649fc2e484c30ed6121c1fa955516c249ee0db82349a4b42bc87290e11a4a42825b6cd2b16d9433693d8f5c9a570d041a190b696db430419e90cc96d314a42da45efa9d64c842f74b2782e203724ddcb4104c2283a083c9bb059a160c37e86f50b6a226408349e9a68649aa4ddc583137622642da49bb93761bd4a7085970b7a27a24f6c9ed0e420bcc3e6887b23e217c24f6cbbf1682283c56a80c726dd26ee2c185b5033214a4297800b0dea53842cb85bd0e062d5c5378b2710461f4c4dd87cf0f9a213443d89ed2a362d1e38e84e5276e099c852834321352c9e5378b570b7a097c1368b2705d7546c12f8b570dfa1bd42de8b6909121b6415882c304562d5c5b484890e3a0bcc3e6887b0f9e21343e5889509ca0bac9db8437168e11741f48a6696d31c746954b278e3a0bcc3e6887b13db2bec2b0937293d70b0c10987b893d32b0455e89b12a362afa1acc35913da2db45b48173079e21e638f932686b321e44d889eb06b20f3c9dd43598e364c9c1ac487993d22c9c1328b67164e1c642b08878973f2e7c26f49ebaa3627aa9ddcb5d07922d9a43cd00110f217b29dbc3c913f14e2e965926902aa01429bec175268b1c8c9a249bb8e3a0bcc178826713c226ea537c5bd0e0629bc51c5325a64a289a9b9c7210bd94d6639085ed11024d02994c2b315594c961598aaaa59709b4ab89458942709b4ab880d328ea550c50949df84ce098c4ef47b9a5ce1ee49654a6f8f9a21ec99493250e4629bc1e785f094df53d45374a3996ae28e412f93590fa64b7c99e9341177d4d66a3e89d4a6531f3c3e6884d10f64bdc992cbbf17221c849924a3985e61c8458049e18566270a4ddc9b92a3626ea4efc9df2a362782175c71d14720bac99485610bd94ca65d684ab171d28e651c82eb85d63fd251cc71d147255645355325879617c25abc9b102e205b44dc4a4196ae) (ReplayFast.packedGroup 6 0x1dfc409874b07be0f9c2038009010e48fc02e4c4580fa24725efc5e51a8d1f5e294833d17be1f5c98b48a1899e134445047d78a5a133c26887d7195a008c6228e0b1143103c3088e771141311601184f909ee311460a8be719e2349c203841508363804707828b18cd311626784cd188a22843ea87db0fc220f46488e0119b6383ca59c6b70961311620a841b1c1e172463347d78a5a13d496183390882311465f87d7080e15bc22f47d7804613d419c844111421f5c405948f89a613341e885e51ab5311627e84fb0a26133c26584d1081e18441ef873b297e1f6c18b923b1156008c6228be9043e32cc02283ad28eb005c03e808ea62f14b4294851309ea133c2688e1b19a60ce401184411ce2103c30883171cef4c5c1ef4bdf89fa13ec27b84f5070a0e0c1b68c3917ba386c71d927f075a199c93a8045002e01f465743e187c22f7ca3a8dfb06860e0c74a85291d392f7e5ef94751bf52f7e1f08bdf09960d0c19e838507020e0c1b68e951c4230fc7448e9d1c82152496183ab0672161c3e2844708ee1c3491c86cd0b6100fe01f80452421324626984cf0af20d4a49ac03706a90f8649a8c9128ea37ec0108343067a3a5471085490672110473b841107c21cec3ed83170a4e06ec66b5475926a324490184f50a2614ac2998e9519ae0d0400f8e210672110473b819518260f82a38c10d09650f8626784d101160f826dac3550fc220da49ac9351bf636d418c546f812a005a6dac935086637ea6c9c0bd00c52a5e091932e926b35b449a8c3f070a51bc66b80230a4e134c26683bb06860cf474a8e21258606d40378193242a02140bd877f10222a5c1e849359ada2f7c26583bb06863a5419e8e2106164b0c2a48667067206d40de806f23e2342c90a8db500fa4054909808f02ce34ec00b8b4503ba24d411f8d92a8df0d0c0dd8e94840f186c10353bf8e520bda21fd4ed277e10faa35c71f09c54cde0ba933688df11bca329210a8b30b7c32c870c9913013c644456b8ad6159428851fd8cae1a1a019c03323f951462aa8336a8831494a28543da1de435c1bf8ee28c3b188430e870ca84f196c386862108a1203640687d8a84b0ae44b354238c8a53624b2c9650dd619da4f4c72102ea0f3c4f454098caa194c28853f98e5a09e495c53e98e564bec3298686a7af05741db522f98d648bc1ab53c78192191438e82f30f961d64412889519de50942098672a7871cb475c53bb8e5209e4aa953b786be0ee29dac053025549ae133926aa6eb05dc1e9806f26ea02129c5c5a710e2016a9c3c177285e1b4c0965377801e0da29bac3d300de4a942e592110e4e181c30487c50a92279c8ff4839901620e29b9c44f06714dbe16093f8944b0ccc512936b8aa21c329a3d1a90ae54d0e9a981f70bae28929a0d443002d259638c8964a6771434287943d002d4ca62df8a7ea64b140419b4dcf89ea373a96dc6fd0de2180a4edc719079e276a96ac56f0ad24a1a969c17513d14b262b58565250d15b62b3856d250d4aae2b892a38e561822894c08b0112440a5b7c10d02223d52522d33b1dc929065208a448f1f1c7c38a8b6e873f0e7c3c79129067a44d2084c525021149f628e94ba8b9304942e44b478d3a2d1a56ac71915a925262fb89488ebf19743af527784ca53ea35ec6a10d7949962e2936a9ac7196c6b143258d420c9290cc69b2a5d47c63319474a30f03449c3517f818e4ed28b1d0a5213a0cfc84d514b8752353a867c6d304754336853909b07223b52831d2771e373c6c1c1838b06e23c1a829d05320c60e0c1c58eeca0c73bcc1c89122a0a7451489583851df1413e1b89120a05b05cca7b4fcb871e0e047794fa580fe18127c8c38106de42e27b9c98f13320f644c34a39956628e450e4f1b9e360dcc1c291869e373c3c1b68f1a9e8b0cf41a19162877b47c41e483bd17453cf62a683ab066d3c4e37e870308a205542414eb3896237c641d87d89bb70dd47894d2b8936129c5d54d25821a50022e3c5c7219a4b6a67bc389071e42ea5cfc71f173d2206440834c980f05cca944b37a64a2af253fc881268129be0b88dda9103220430649eb93d62afa519ca2105662a9a4d0ceb31e7a04347e94923a1820e3c876492182f60b249644899805a4aaa448c5232059201e7b68f7b081e3dca128c23b04a208e2400c51b23d91d861b690528c4b109c51945ed9f96149429390c48bab175420d8411229517568968413224917262158a328b8f4b6c209841b21791516308863a8a6b1bbc22e447588ea0f241e7897088eb25b41e589a0883b173c93a8ade85e307b446442ed8316301a14bc62522fd0a1e01a948e841f518c0c740ad8a42064a018c2970b9a0a1c00585cb0b92171c01886f529c21bf4381833708be117410786d70daa0ac41618489084612e4217901108de1bbc1b180c102aa05340ae82f1010a01441dd85fb083a02b412f80a71b5237c2056c9b105da2af426f88450ffe02b2176d2d905da1f2c3ac80e313a10bc603f86050ab206ec2f695450a6a1f1c09c8a1d15a22a3c0b589fc852f0a5c03686e30bae175437a94e100621bf4381833705e209ec44c91a514fe1b5c36a9203037606d415882c309120f547fb9377194207042d580112542108495b889108ea101c22984b90016151233ccb31077e2cda2a2c5451f9e42ec93b8cf08a8b)) (q (ReplayFast.packedGroup 6 0x3645e58bcd169a14fc1408bce8c671f5c1868809099a260c2d08b7b07061dcc23884cb0c6620e47384633861a202426685a107c22dec1c2838308ee349c40e8755101e30e431984c9020604946458021246d18ce69388131106184429186ab28d218ca407c7d7099a260c4cf8b7b099648e41e58bac8ee70f843eb80091012168423b8471061a134c26584cd06ce49fc120800f07060e1461c8c331786309c4cf840f247216c425c8b9a8c17004c05f45a18b42182c3b982408c1716843eb800908e252bc5e88def08ee2024265835f08ea0c344cf85bb08a215241d5860b0ae51dce26984cd07962e8a2d0c5a1080e11dc40480090fae0c746f7880f0ee60902407cbd10996172c62f477397a20c3426984cb099a49fc4bc8c0f133e1dca2d0c47710120c3400487d709a6132c266880f085e37bc5e885a124fe25e41208c0f133e0ef43b9c38b247237d22d0c3e108e211dc407842f1bc6349c40a880b17a200246f784b910120c343eb84cb099a16844b687731bea16c491c899f8a8e196c2884773899a134c3b985db07a11dce2668bbc8b430f842388477101e10bc6f18d271036184418380091bde12e422988090fae13341e58cad0ae6267c2d88bc10a6e37d42d0859b0ee532b623b880f085e2f440048def08a6202426583bb0b96219437985fd1bea0e2c6078867170311246564867a7ae4042432c5cb09961c34408c4472549203e00487d709a6132c2668b9b16f6117c32b831d1bde2f441e586810e1a172c5d6480980ba0d7426984cd15ad090626984cd16e5017626784cd15e500261f08009068635d4a26886700ba0dc41c58dd7181e01141fe82411bc50ff6220842308e246bc28383fc84830d0c997812519b63184441841329750176433944d1aea0f840048343099e134402e8c0f0482375c4088809101e204c43988651bc6184469383e719b6101c2098087262d21962208b809023177c26984cd07a109062ef84d3099a32443f9880b07a10176433944d1aea0f8400483430bbe145c26984cd00ba329c0db92311b3619bc2b1881110c901761a1947518c210c402e82411bc551d62ef84d3099a223c3bf881190220f42433c867289b1f5c9018d7507c200241a184d1099a37a41c38c671bc611045c14d759aea0f8400483430fae0d046e88e0f070e319ca47831c9aeb0d0c3eb8341295e37425c0c4cf09a211c45c045818b024c3a655c83d0965219e3eb94ae90c7206c445485f984e52cc60a85818a02279a01ec4d3099e00f42c0835a907316d42dc85cb0e4e1a6c386865b195500263eb83e1099e13441a18341240637d46e8886310be329c1208de30c2220e420584131bd2318443380bf02060494607801b136e1ddc3bf88130e960f9c004805690cf184426784d1010e00341f3881d0f0226dca268c0e90bf145c6a385e9036e366c33788672462158c42f87a5102653546f189e7088214042aa8401258e33a46ba808728e9535626784d10c22104c1f38c61011a089c6ba52318a7a334e0d78ce890cf06dc6cd88671bc62ea63088d271026220c60f486789a213342208ba890c70d0c1a087d72406374418583e10a2e101c6698de30846109c4f384411bd2318429b88671b3619bc6a385e90ac6218c439863d0d5635e2433c5050fae0f8426784cd036e329c00f88330f022104433888d2462184c6ba809f29aa12c41c4836f181e53046eb54d58a6e13fc28b86ab0c5216c42ed8562a463145c4f84cd3880e18446938813110620e46538c1f036e366a41ccd27103a1e0428b81908faf0f8427a87d70a5614cc29788391d1e334c1a08e1b13ce39c418c84070866349c645881d003e48c241cc8390a5651b473594d510ea39f2a47c4251c1520e6299831929b220e443a94f090730c64212840710ea39941c3923f1072523aa78c4071a4e20743c094d529ba53ae2198c7ea9bb007c41954d990ea10946618cbf29ab0e1c63354c98f024c123ebc7d707c152ee4098d26926b134c2678934a967309c5f1930f18290a2e215828aa8eb08fc62b523f899e1334a594d27899e134430883de8faf13f427d84f70a2613d426784cb09a21f5c6938343067a2f6c70a83370cce0ce42208e6b081e18441ef873b0fb601bc91f8317247600746428c33188a51d291fcbdb070a0e041b68c331cfa38d4675847924e9349e3eb8def068237446938c0f09ea0ce42208de30c220cdc33384d3099a01bc91f8d470bd252ec40e88150f02202c4db83d1194e0e2c2988df4a977133c26883e707be021c0458407262f02fc630523f97a213f427d84cb02ee4ec40b34e778e9e48da693c4f5067211046f18611066e199c5e884fd09f613dc26984cf099613442668d271bd2102c1ef8815101601f46758d47123a17a400b83d101f60dbc93a8dd69a4f13d419b866717a213f427d84f7099e132c26683bb195a01bc03e8ceb2422351c48e85cb0bd2005c07d8bb699d701f46844cada4ea0eb423c807d02cd1f5e29487d71bea33ac1c5838706e2303c6f48cad1bad336e092812918c249f46dd4cad808a13dc66d8de31a4e20743c08cac9a4f184427e84fb099e13441f38087002d33ae29487d71bea32b43bf881109a613345ef83d0995b14b4a648ca698cf133c26886110816319c67583de98cf133c26686b7081612c202ec611099e134400d93050eee) (q (ReplayFast.packedGroup 6 0x134c2668241029e00243eb83e124321a6c3738b73101e121ca5780fb099a134c52c840713fe1dcc0559316901f134c26687d704821a6c2688b9d08860fd426984cd16e625ec4bc840709960c741de83130e4e1d969728bd10e191b9e34d847f090a056420384d1099a134c5ce83f508861a6c4bd8979099614fc94286810daa35743864241829e134c26884cd04821b9c3b28b9d17362e9c406c3e9097232f23b2c7650dce053c3eb84cd101a114c407480d8776260c4c286db0b962032407c3bb0fae053c3738241099a117c942880f24220ec40ab830b09021b6c25c89a6901f1b9c942845f0482053c00487d70996133437a86fd0e16172c23f9347085e12e43e28b928dcf053c00487d709a6133c26584d1099a0eec5d88ba11756114c40792110dea1bf438585cb00164d1c6b34241829e00243eb84d3099e13341dd876504822e845d5845314162ee440783b308821b9a407c4cd099e134c0378ba08dcf1334267899509a62e844cb86e70766484422386fd0b9e338c5098627167e080c762921f24ed09060a787650d56134c266880f12f22e6c4bd83e90482120407fc0ff01f6005a120c4cd09a600241f4897b12f2053c3eb842f097609041de87c50ace11a42438aa901fe005a407c3bb029e20243eb814f0eca1aac00483e1099e132c37a86fd0e16172c407845307d24d1c23f8e351cd610bc6938def258a52fc747480f8b961334406cbad07962dea405c3f519c51d9626884cd0776053c2698b9d0eca202603792108ecb134426684d3173a172c5d983cb1705116e22d87648f8b38d41b68dee8ee70e04207838506da106c7188c1b18da172471546db87624844220833102ae11a4243447b9c5a0ec2234c69f0d4614420a7c6db029e0c3400487d707c2134c26784cd08f639f43768def070210544b68b8716e62dec1ae835f08a60fa421b89f71722028c234833d0b76099470a8b2f088e4b2a376c7d7240511ee3fc87d7061a1b6c266847b12da134c5b984cf170e0d744cf814f00120f8437687c50ee62dec229843713ee2e44051846904ca284c59747c589a613345b984cf170e0d7c4b686db061a0fdc00b4773881e105473246ed87c20c340a786db08f6134c2668b73099e2e1c1ae8de90dda37d435b8b930d361b543938bdf171d1bb65e884d3099a2dcc2678b8712da1f5c265883888f71b6c0a787d707c2132c3b98381070e0e2440487f917a237d42c387c508f6011464e87c50b0e2f4418684cb099a378c20586ed008a202a404d203181d1dce3eb9203029e1b6c18687d707c237a41c183851d0630b42c380450f8a49fc40483d70ee6202e6c9843690131f142c3814f17ae1b6c3eb84cb1cca11ee221847b247216d23b9cbd70996133420786ed930620e236dc633099e13342688bb106ba262c5c1814f061a00243eb83ad0db614442a48e7d0702480c6f746db8a020ce2319c4d1099a134c5ce453f89a613341d58b9a88d31bb409d81470dce11a21e8c06f076d0eae73e8415063a37ba0a7c14f07560eb626984d1099a2e0c5ce83cb254a2eca1d5c14f09a213345c1814f061a134c26884cd075a11dc1e88b9d075614fc31983cb176518ce26884cd13161f5c265845d2812317229fc0090df20ce426585490aa22f6c38643d189fe0d7419943ad829e133c26884cd1761053e18680090fae133c26584cd077620241e8814f0a7e49d41b18369001e01249018def17a2303c4cf8633076e0eb45c383cb07162edc6fa817724721b1c2634633899e13342d0c5cb170e0f2c5db453f87a22024262414f87a220240a7853f098b01341b4414f87a20c343eb83e109a6133c26584cd077605340a78151132a2e842d08633076e111c19886db1756106c2078c79023a131236dc4cd07a2133c0a784d317420eec0a685a10c660edc2238809061a00243eb845314162ee436d826514262cfa36dc6ed0276051c373922a898b131494a845e8c671c0c1d584508b430f442118177098514fe1e8880906c614fc22083bb0b42058c38583b68b4314fc22288090996059c02491ae875b11241d681668a7f0f841e88809099e133493a8369009214fc6138385170d14fe291840f1a4e1cec3ed853f070a007418b453f89962f0c0b38449067a30521e8c77307c220242d08477061a134c266853f080e10c422984b90c66349c40a873b10161f6c36d85db101a203c1e88bc509960e0c64588112471203e406830d101216841f087730a7e10c422984b9080e18cc693873b0fb61b6c188847908ee48ec1c18385254a203c0dd819c901f112422384cb247233ac61c480d87c214fc20386331a4e1cec3ed84310ee6002440485a109962f6c642923b070a0cf46198b811c291b6e00487d707c20eec2d884750db63a3c642838324751b6e2b986db133e203a319c53f08a610c4203877307c21684291847708e200243eb83bb1cd631e4010880d0c6615cc36d880f8a92219a406c447067a382a319c5db17a6134c26688650bfa39c41c18317101a0f4229fc77306be0f843eb80091012168423b84710a7e106c2078c791cd618cc73884cd07062b32319cbd3061a132c266943b184e0e144b6899f247216c436691a90e1a14441d59187002d14fe3b987d7001220242d08311061a132c2668b7b13060e0c1c2853f0c6620e4747453f899a0b745e18bdd295a) (ReplayFast.packedGroup 6 0x11846734ba388e2100a5d0c1a703ed2e76063949724ed220613081f91101045607582b7022911be0e8807308dd2e6e13093ac972307748eb4af1882a4e4a507c4d72741280630f821a87e313e42d840fb81f60fc4240429b8536086a4ffc1b5129207da4b2c177025d1f3638c87cb0f9a225443d896487830f34578406780ce283c4fb83c113fd019e5008066970305541554b6f8e2e03b424e8c9688db138c9de846c96cf1a84ab34b618e2647ea397c72f1d712d3613582f496970af4587c27705e922fe0e88047117d201e2ea88069427284c79d8f1107063c9a466c8cd1196005a52cc389070e3c3a103c08d040d284e509838507224762509d1a1071646424d3c58706d1267e0b893c6932b45748ad834122ad262e2b4856f0a212616a3381669307142c27e85b892f325e47768ef306da3bc24bcc97922460dcc8904979870a4ba244cc50509fa15ca2d4c3830b5122463738ee8910f147c28c852323d921de28c889090cf006c0c9946300ad2196a088b00907313d419c4831856221da408c4ff09ee15ca405c65904b11f5e10682548ddb4ec409541b9a5ca180a0d1c3a3258500a66a280291be606e43eb86ed03451f5e16e92bd290a37541bf8c0c837306e46cc80290e16068c408943f0fad068e6a281b91b32202c16f82e1034629ca408cd450372366440582df03f2203e54d826113a5202e08b82dd05be0b8416d8a77151a1bb411f81d303a235cc28394a68faf0b7c16d8773951e2acc1318ad083730b746a280291be61dcc95e9485181a37541bf87d70372202c6dc81f905c2074c2ba822927ba32920dccd45005237cc0dc85e1037a37b20dcc2db005237cc3b99485181a0b7417081d3257a37541bf85750e161be455f93dd0c0606e4652480b83f22a8c15982b527151f5e0148df30ee6521460682dd257a37541bf87c585c229e23b9c0291a8a346c37687731b7208ac3b98db91be608a4652929703391dce17082dd14ea0b6c53b87010df20ac415a86d7151100a66a282dd02a2056417082db00520ac4a3c8d1b0dda38a453b8a751b320a041598d73142a1d9611093b501b100a66a294790dda0b7c17082db005229dc53981bd1b32068e13089be805335146dc94790dda045c16f82e10ee629cc01482291b32088c3b240299a8a51e437682e105b629dca4c8117033632940df801b04be068c014827b137e3fb45434773822e066c3b9819d0f7b08ac0df477381b235cc6f681170df20b7c38382e1045236643438df9047e19bc58741a39a36045c37681a28ecb08fc6b946ed822e077468d46e785c62d822d4c31111620e141c08f32874317141d044cb8af616a2065cb6f1d42043c76b402b94962dfc2548b7a804f00ac6f580270196019219dc181006a1cc2013c02703763312195c5ff0b6d0a660bf88988057009c9068cc4804f00ac14c8065004e13641a083d51c9d009e0138deb26660a6601387f91bd5032e19f802ba90e3842013c02700fe1d92013c4d509b21dcc6f58027106238ca013c0270a4a3a2a013cc2f006e1dcc6f594871c220c0c00d817d03261dfc01586e70e7a00b406580271d15032e203833b26320192015c7f90195009e376801b03261df4439877f0ea61ddc409878b006e0c0c0be8bd509961364373873d1946516c05a863b288200b401580271b8e05ac08287410eda052442287bd0f6a481ca0e886f1b124ce4a4892a71cce34c41f1829906562d2a3b9cc2f0036149c0c9877f0fba1f149cf87731c651f16745841b081e34046404773915639bc742476589b2393c703833d00ca4b0c70845458a4a33b42a246e78116022437346ed8c261844373cd892922399a274c3cd28d5139e045841307cb18441f241c7806a068e37384e909ce068c0e346e783261b6c3bb84ed0f16071a36dd4450325168639786028ad712a40b793ea8acb4b94304453f82ee04b223dc17b05e90fd60ab83b687c3040435382aa875b177c5c743ab93762d9a0a7d3770a2100261dd814f09a6133c2668009174220242668009099e134c2d08ba084830ec41d9870302af0574228411382ae121a004c113029e002412085cb061e1f5c1d583ad08ea202a1d5c14f0226002412085d313cd09061dd880880130024089814f0fae13341dd83ab08f60c2c12092110db6055c4d3869b090d09060a786fd18860eec08983f50482101c01884c887570eec26884cd176a1a6c2438b8302ae0f2c90885cb176500260a783bb022620243eb824102260f841dd8009029e0eac29f86fd1886101c5e4453f8776053c1208113080e115c2208ade8757101c1d583f5110e116e1d883b30dfa4f4a1fac47f09021bf49ed41138482101c0a780090fae0f8426984d1099a2e744bc897b0dce2e9c3178ba50cae116c29f811308fe120423481550a921142089c3e10fae002426884cd09a62e7412086e7174e18bc5d2840708b614fc4ff814f07ea134c2669349169625ec4bc811314b24d5c351856b0be1044e256811288b7134c26684d1173a0f8412086e7174e18bc5d2856507ea11cc37684cd09a613445ce865712f625e4120814f0fae0f842658b73077a1dcc3958764822702ac089414182024da2089c1410276051c15b845b0225159626684d307c209043738ba70c5e2e944bd8979080e053c00487d709922dcc18e83bd18861f142b284688dcf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1334184830b061a0c3c05387570eb22084424901d26120eec2448437017a3664475814127ca11fc22d88e502aa1bec473944908a20e6ca1a88e8814f24cc185830f0a6a051412f8265014e2f2c471414582e61c54266840705fe0c24185830f0c5210dc24493091092211444a882d18ba038c47188b5018204f40a280c9018612ec4a8894d12a61144347934f262a18fc42c834f0c2a19cc33b853907c618b4a1c4629814602f406f80c711c5185630a86290ce524f6185830f126e1bbc49e4d9986160c3c32286471b312d0e2e28b42a0df2624377895292d7123c252896a917315ac9f58173117140fe6f988c2a0131c8c38b89a89fbb25040fc89a29fb70c2c1868f6987aa3d9e03783b89e1f0c8c932485d8e4207e42f944e38e3e0f1c2df885d109a138a774c14109853a361a58fd892bb25740a089888d7f1a3c38b86be9d17149c9cf4e8582b61c3273ec5230c26081c3d7888d292937e632c82568f4f08fc10387a7241237e2735c17d0a4215e4a1081929ccf1c543254e4f803631aa0e3c01b038d38e629094a3032538ce018933e9c2b0ac417289071c231cb417b4b818416095c12a86fb170137e62a19258933b12349d548f391d626744794df396a6241a6f6c30d061e03b4075891b028223fa6f5c14b05f12d3638d84dc82f305e41638b4c9bab09dc5e54dc786ee46ca4cec99d135136e64d184911331366647186ef11d12676248899c997b0c341878cbc9b2716fc43c48eb91d61274254899691d723b424788ea8d830adc3604d898bae0c2c1868075077135d6184830f224e452420791509ae70c2c18685cb0771357628684fb0a12140caa446df80ea1b7a405c20b10152e7e1e6859f173d352e582950d1455351613795269a634f8c6a781f69a471b34363870c8d170adc3454d1b8c3a100a680c55104b533b61e9860499cf110421b45518aa2198c19c4ce58d9235e266dc71f0ac215da401c80324c933167468391186132b615a86c094b71234253849f14b5329603783d3010932761c883791c71325e3928686990b154432b8338853f164414f81d899030e3c1bc8e2e8b07160c2c2870c98bb031c1329412985f4adc288858903e930369d8817702ce0214030920097bf160c2c4933e839b07342e8933e97bb1ffc9324bdb8c9e0324a88936297af0ddc89c49ed80e627b2307cbd70bd2183a5ebd18d0bca46725ead3e30b552bde8f98af697a71bc41564bcf87062f3a5e8c8ab003a4f325e7c37123092aa655484c6974716245d14bcd806e01625e5c2c725752f26037806b06cd2f16302800b0b721c9c3044bc3a012018a51fc6f30e0618220e4c281147e07225d2c1dd050229d25d1ce1703a6011c0fb49ed86c248423cfc0c92a2250d23c6c06d03ed1cf603785cb07a64842271c16f0922138a39cc58919b1168e1e7938f29d90f6e005860284c7198ca9241fd88e20a5a0d0c09908e2108c4f68ba3088a141c5d2400187220f6c1bf90ff0716440439c82630342013c837857b030200bc28a8393220a000484a85e1178a40fc0d78fdb003626dc0fe877908be1cdc6a5400187b60e4439e90fd06fe43fc0d0804f20de15ec01787390a2a0004016903f035e42547ed85e1136e1ddc3bf877b0f161d2c3d0886b256a015c10085a304fe040c15982e30d560b3c87d473d87220e2c1ed910106fe43fc0d08049009a00a46bb83a3066a1124041816684c714f429d903f0e7a43f20fec43108463d9c881910b22520c1c9d241a187b60e4484a8bc3207e0dfc87f8739071644045e489b71fb606dc87c81a120de164c2d583a7179506862f0853d0a2a2e440ee878d24121cdc3cf81a10ac6098c0fe4bc98e72178429e851507220e2c1ed910106fe43fc3bb87790f161ccc39b8b910ac641bc33285ab19ca0e5c87e802d20260cba5e2cb9103ba1e349048d2297871ce428a837f07220f6c87f838b220242542f0873d21fa14ec0d981af21f23f6c4db87790e6e158c337910a974b337c0b3473987b60e4439c8ba5207d2e9e2c7847706d11cf61d194508e730f6c1c887391ece00641c59101072644141bf90ff02fe2f1402483a717860d9c2d5847109fe41bc8949103066e00d418390fd005a1cf43c98ba6978b0e441ed819b178a2f24837837f21fe164c0278bcba42a07525e4c39107b62f2487e9095172207743c692091af92f261ed8391071644041bf90ff07462f1239cc39107b61ce48834bc380920e9c1b24ba79722425239cc3db07220e2c88080291aee0e4c882837f21fe2e9c23b8bc31ed61ce25e2c39107160f6c880837f21fe16ac1ea906f0bb642540ee8b910f1a1e7c0ff4bc38bf60e941ea4bc18a0213e42b94ba7974e1ce639c845e974f0e4c1c883db220a1ce426181270982165c3928ba7175b1bec36b4ba787220f6c1bf90ff072644146bb80290e720e2c88092b309821c94186870d0b1e0da400792d4974b06d4883473987220f6c1c9843122090f6e1ed83930632483c2178f688a571acc90143db87260dfc1c5831907b6480c2178ba722250f6e18c842f0726446c1c9873906fe443c027907106060c6490185330a563f7488c888f0a761ddc1ed861117591ce639c8319085e0e4c5d28319175b109488b4ba58632101c1eb808b10ea48345d24ba7a21e1acc8864ba586fe0e4c8878fdd2236445c1b48611111e) (ReplayFast.packedGroup 6 0x114c4c789a311ae4f840b987b50eba1dc21e1c0a70ae219ec034830906160c3418784070baa47dc3cc84511346235c0608c0704830eec12083c28f330c3c18680e9002a143410d81410406255c034898f1ee6193c06688288ee301a49d640e9814e09bc074476d8e464b4a074c92b0eda029c32c922301d22304064817111ee029c2b8806906120c2c07187570ffe4a94487839f06460eec932476d814e192e9f389068a6b193c29a42698c22008c134464980164cfa034c069118118b6185830d07760f141e78adf12f501a612f80a72786241c0b8826100d2004428481d70c5a19242ac81b51fee143427d85090a06552449588f7079e1c8c2e084e526422172324c0110a12075c05393c3120e143427d85030c9223fcaa488fb125624cc1e793cf056a4d140fc88f68c5b097c05393c3120e09842b8862d0c93029c64b865911f518b605385710e56097c27d85090b7250fc38186868c1b47f422b45c58a86022c14c42f18dfa1b62134c40f288101a6469826100d223ea08ac4e5108a1ffc1344069814e196403488d305a60c3c186814104be0c2c405820b0fa603040aa815d1bf2069c08a90090c1a0ee417885c48c1b029c405815504160044284860c8b8b25dc4bd864b11cd045612f88d300d2029c1058df9034e19643e9830b061e1bbc0b8830d028209fc8048115127e265c07888ce822b029c32c87d32012082c6fc81a70336202c0aa80c1061e0c340a0830b0dde04540b882d304fe18b44c68941116e26a42e2868f05e223b447980ed05721d043b68771119a228c41787990c92193492a93351fb10bc6008850905e118b605386590fa6402440580c105a6192c053820b1bf2069c4058155002214240ea82a705822382178c2c103aa0a9a034c06911a6098447d406991a609840b8806904be029c10581a71bf101a612f80a711b219643e980a711b2196412f82f100d20f0639585710d0d01a612f83c100d1183637e935c80d32364306894100d225ea306c0a70cb20c3c186814106162b7c31683bb0b7a1bf44b789971fba268c41887c285e3029c008894700d2202c105898102aa0bc46fc43c191b2097c05380110782250c405820b00d205546fc897d05e318b437e82f1055d0f0646c813f061e0c340a0825f11c624fc24792f7108a20b49a78939091e4bdc425887b04be029c1e0834b079a167c70a893b0c1a16f431648e380d207e42e080a70cb20c3c186814112d62e7c96c8969056218b437e87c291b30c2c186893700d2253c56f873d0c5a0eec4ab85bd00622534804895503f24c9c2cf895a84b7196412d48d58e2a4c22469c25f120e0af470880a691a3241c15f93be919f0c34187895c919b0b645a146b18c8e1ac2463d13b1de9231637d86d8918700c430348b9995a4c4497b48b5a8c23c748c4837f1e211ac61328d908ce70c4c30740a7814e117a29ac3d92a450516018878c814f029c0a244658062180a053cd5d06160c3c22e86ef014e23041dd927311f5029e053846506161174186830f04821c9c3778d5d0e36404c2bf892f0a6a1564339901d1092211444a87ff1d8a254c4a7894d272224f403689ff24c519ce38d80150022235446288cf119a123426e8849108a22543ff9501272240fa29ac46509f61424184830b178a2db2232c30b061e11743778d5d014e0c346d786b104820f0c38d857f002a0044232901d09ba235424688cc88cb1c6c266857f061a0c3c42488450eb219cc46a88c50a6a235c46782d70ac216fc8e591b508ca2162339c57f061a31744a98957129e19cc4a642c985921b62410c17328151ac605380311fb519ce1e6901d108a1ffc1a59355236a050ca8391b887870f0c1e7897c8c5b0c2c1868f668c531c6c4694615a60213822bfc4b9197914e60648cee8a6b143427d85090a060c2c18786450c8e234437788c488b705cc35842ff80da2e8217bc5c113b503c62e280f0828b143427d85090a06553a08ac4d1099e2622053cd5d06120c341878933014e040c0a2890b022a0504263843701460bfc4cd8fef1be60bdc48341159216051449980a709521c540b79309108e22243b188450f76040c203845b120e0ae4a86868d12c21a4408a933925de22e492a805528e5116e1718df309521c540b79309108e222442287ff020613ec2848309061a116c15885b929ce3c6c6f688ff11ee15fc3608b6106fe24ac39e939d121d116e254871502de4c2442388890ec623fc15b81150d82165c8ac439b841608d217bc4a90e2a05bc98488470ec621243ac830b061e0d3c4af82f701be532c063906e85ef0af4008850904be0bd417b81d502962f4a1a7c2b725d90bfe38a84a902de4c244238763284a259c48382b102f61c5498488490eb20c2c187929b0de60bd412f826b01be532c06080c708a225420a2c933014e005400888d9119a05bc185830d028a233c6c492a515be230c46b83bb0b82167ca71414589521c540b79309108e22243b18845105a1ffc3dd830d061e0efc74688d50282231c15b8115270a1b045b081c106fe235c9ce931f1185029e28684fb0a12140caa889330e2a0c24185830d061e05cc05388f1017a10dc24484bb261225d44cd8849108a1d643ff901313221bbc4ac814512fe01bc6b983b9135616f40058b9e828b0f240638173272225146f9826101c5029e0b989330e2a)) (q (ReplayFast.packedGroup 6 0x493402848eb81920ca2474c6b70b4d239e309944091cb4ecc62b48038646200a471c6fd0c1123860ac8e848cdb05bc33648d98e2e32b242ec5c110b9235e15c8b6e8b530eec2d448d38e32508a468c69b25210a36489828c901709bc405429b81360a6a467c01b10f923362918af090ef149c43b47d7819e1f5a3c7c7230f1d23062e789ec8013002463948b78012355a453c0091bb9228e0048e52910b0024726485b8012360a42cc0091b4d20c60048d289053002465c4799801230823b8c0091cb11b960048e248dc3002472346c58012397a346c0091c0919d600c8d248cdb1c546e143f38a1e0fca325c16b2a0512360c1917e850f006c143441d883a0f421dfc16b0dc90d2e1608d2c851b163448242898b7e5412138cffb1a79098e1338fec8303060470c4255895634aa123c16b240d079e1308928829302f4096400f848e052433693750cda0524285800f06ce48640f38793030e0624484890d12320d2c83d904703ba42b2123c927048e079c3cc8903123e4cf43e7884d02ea13f428585b5121213a42468919029219b425e86dc83cf24240a4866d03ce247c1e683bf124e4dd44864247829219b43c981f90596240a0f3c24700fe00440c581890cda4b9c47e82550502242428584fd03ce176c2da81490a1e141436e84bf097a0c74488814f06263b44840837f20f90956484850b09fa079c2ed85b5031619b40a482550dba12fc18e8911062644240008eea84ab01fc123c18b031219b497388fd03ce05243c982cb0d8a07e448141e78292062c0c4866d25ce1e4c007850b11fa249c9ba891f121a0d9c4849219133a24620f2c27b0465078e80e82650a0621220a4c2630316062433692e70f26061c34688fd11ba247c075816f03ce20a4819828d03ca078c12388f90292095448142478f26078c0f284cd05b2091c39186e083cf133446e816f0316062433692e711fa03ac3c982d9030a192c140828912061dc445e892d0e3609c412f826b11f2191c2818b9d03ce216a0a4c4cd0f260b640c581870e464cf43e787c9029219d442c468d8f26062c0c4866d25ce237448f800b253e240c32581f9124e143c27e850b0a0a22f4346954f105e4aac47c83bb0f8309847fa468d8d1a2422370d3ff1205098e33693ff123e20c4266818b031219b4973879305b2061c48188dd0c9605d439180eb1a2e40c48368d1920ca002c0f081f9124e1c9c37081490f821f3c14a82ef0d1208fc38688f90cb2098c22e48318316062433692e711f919b63cc818b031220c449888850cda0ae415380f511b9221613889311062143c27e850b0a0a554413688f904f624b412f818502e2229c28187ca90631e64481482f8316061c13a8df890531e4c0c58187031241b484981dd2079206e0048dc08cdb19b448146758c7e19d23e9c17b161d1e6613b8271830a062c11942558316061c138825704aa1bcc17cc14d05f11e4e37188f48ee3062c0c2827904651b860c581870182091447c826d04a91b160c581890d8742641409066848f0a341228247255119b615a88fc8c97237415988fc8c6b13f4316c50b0b69186e0c5818905864b9a2eac6c50dc21b0a2bfc6fb0de60af46f582aa8a1b2f547fb45098e364002281c0c70eb21ecc06f92770146506a27dc44126a50f9e15582a70b2231321e1c3c31f22435c1b690be8787434c86f837521750a662a182988197032c858430f8b964a8a186cefd22d604347c1430b890e120434d84c88483034c3319010814f3b7485c839121b101a629485b080233574053864b00d223dc00881f9061501a612080110e3e01a428684fb0a12140c6f9830b00161e340d388fb1f7e5542185c01100d227a2184c611289e19b2120c62d002103a60bb94068023004449540159dee0cfc7774011814e09ec12080110d560f0438180a70e5613ec284931a8023004412080a704f603a4034830906160c3449588fb11ee1cac1cf91fd0776245c1d0873d121d004612080a704f63624495890f0e5647f448b832300220904053827b00d21994185830f226a44c428c91370c2218d444287370ac60c2c034830f2262103c29e84ef208606bc7f24011814e09ec07480690a1a0054008850906120c2c186830f223e448489283c303b636242bf84610282086c0eb90f920e6023430d890f113e0c8c3c9881b07cd15fe1e18d890612029c13d8069061a4484487891b0696242a1e1c0110a1207540748503035a029c13d8069061241cc820909b03ba23da120c0a704f603a403480110a120c24281830b061a0c3c2b889570786447c120898708a6263c4d180cd064625f46c48943035a41042bf8437091217540a081d5133241cc0ee87711afe23bc9fc89068ee303a44ab82d700d207740f18d7f1cce23444d645d58afe029c13d80e90a1a005410d81bb046d15fe05385710482261c4d183c304f601a41848431017a449c4778db9095215fc4d642418612029c13d8069061e0f0c892912d0ae2101c2ea840b11ae09044d143c3814e09ec034801506120c3c1e18771080e201c8fb8d7503765202120c0e912ae01a4185830d061e031c0b995290482115a3b8c0a70ae203a44ab8069130e114c4c789a311ae05cc5ed80e9014e15c44ab8453131e033446b89a304f601a419e86af065226b449089068787029c2b880e912ae01a410183c3130e) (q (ReplayFast.packedGroup 6 0x2f946028c4102a633c45f58685247630043ec822310d64a64605418382a6333c0c1431580fe054c61d8c8d1d3e0de40c193cb247506e626c89468307054c1bc8037003a0162043c495063e01fc26c84d7066a054c203831508b2021c711841b18d1021e203815306220c0426b84d509b2021c6db92dd1882324c0dc9491259e0ffc6ca8507001a060c0da836b1a1a390c2a1802d047e00dc39a4087880e054c18084d709aa136420d840f12ee2f9463d8857259e0ffc0c18507010e00340da836b189231bc016823f006e23920b2c15309b24b0c03f8c17003a0f542ed85ff1c3a0e4445585f50fbe380c3a6949b1709054e0a9812f004e135c217845682a71c2437b84d902a6059465483d5073206ec301439982a601fc608831f18c600646fe812f004e38242118de50732222c3a98cd1246e36f408186fe8733054c18f812f004e01fc7048407073237f44b094c28733054c26c83d51bfa145c28e80650bfe37da18fc12f2416009a0b2c15300fe304400d8dfd0a4a0f1c4b0812f004e13540c988670efa040c43984c3098e101c5f0415382a6377c26c85f082a7059418f8ddf025e009c38486f702a613646a48609092a367417e954505ca24ac6de431f8e121bdc3038ddf1bee0c7c2f28d48863f377c26c94871ba60c7c6ec83991bed0c7e18f816582ca054c042495ba60a006ca4643dd8e121bdc26c8e6f07b90f1e01b8035078d25663c08be6925704a437f485789ae135442b48938c2608fc9f69217183d1c160b5879e84eb09d422e46ff825e009c26a8e968d0b48ec3ea87a50112184c9f6852324760c6c3ed82651bfd125626b868508b9122e29294ce878f3764a4d8d1e878314640108316863748ec010889282131adc08441b989ae1354043808b07fe39e20b0c1f914fd04be0dc812f1599056e1308b2e825f04bc4ac84d50372058406489750636122437f86f705921b6415883c10e46056c9b843c19692290a0b0d47f1365056e12f89750dee1bfc24486d50b5e16b40dc826104ce058438283c112562cca097c31b03721bdc38284d5025e097c4b4895b2572125413383c112dd04be70f8969037212240a9815b09aa1364245896f017a4fe4097849505620f1c7fa497798b61a14679496f97162e6224acb59091e2d7a1e3cb77091e537c5b8431b83722b3418d81b909aa4a0a18dc31b078e25bc05e848b837213542458b87172612545bd496f878e25a624486ff0dee4baa245c9690942122c5c6496996fe123c5bc495b93f627d21e3c1b914390c6e0dc848902a6056c4ad812d143a12240ad815312b604b44b784d503720c6c1e3896909b204341ea8c2292eb06e426a897517262e1c24e8a5092eb25ac52a848f149d25a6244815b02a6256c096831b0372135426c896912df06e45664969878e4b8a4adc1b9159a12244ad8a0d09aa06e44b4496b892212a45c649699596123c569495b89121bfc37b85b70db20b344ad84890f36135426b895d080a4e5421b43c7878e294c2488b8892b706e426a895b12cf259c2518b7492cf293c2458a4a92bb141c27c85b4863706e426a84d916e22dcc2488a4883730c6c0dc84d912ce0dbc1ba925f272a0c6c4b3837506f625745018df68637135426c8e6f06360d8a4b3c1b909b2259c6ec83811cfd259e0dc84d907aa4e544ae495f8a5e16d20dcc7090dee257c301895f0e121bdc304896709b213540dc836312d24e546ec496992ce136426a81b906c60e3c03f8c1c92bf259c26c84d503720d8c3fc895f1bb238f41c085ff1c4d259e1b7837b06ea259c4b485ff0ff237da4b4c7090dee25a24b3c37506fa0dbc38486f70c064e54608807f1bbd06e638486f712ce06e41b7837512d325a46ef41b98372161c4b38e270702376438486f712d31fe430449678372161c27f89672526380c0dc85ff0b0e259c03284f724060cfc6ec4967837217fc1be807f272a2f624b0c6110c263794a488d7683731bdc18d81b912be38f41ba8df692bf0e341bd8dd892bb25741c3837b1c4d257671e836f1cb506e627b850b0a0e1fe40dc431b89ee135426c928d06ca0c6c4ae8df7072630424aec38d071e30ea4adc4d512b62974528849314c9256e26a8a5704aa2dea4acca6114991f5e06382628ebf53fc0d3875f03321f5c48289408aff193ca9142f984d615fc3e182590de20be24abc1710e3a505231dc6130a3a1ae42bd863b11061e2c3d281c892ab311400b4411811610441f140ad8eee02b24a9c3932185254638f85f285931ca4164494f922e04b24a6c04f0b2607524a3c5ff07a90e6e160839a928b1a6c36b430f8ae20c3a2a6c54d26d51f9e2a1802d03ba0cbc3f38d7c86b3161c05e8359047500460088c2e92870044606494180224be249fc01128dd24f6008898a92770044a60414f8022053a234c01108d106e600881b881ff004407f46ed80221bb22b2c0110ac924e600893408adb00442b6493780224b22499c01127d124c60089408925f00449b642ed80220bb2495c011259524a60088b54923700445be491780224ec2489c011168924460088ce2921f0044a18490b802249a2483c0112425241600892b691ff00449e242178022085a47ec01125f523ee008924a91ef004491a48f580224a52479c011251523c6008928691df004490045bb802216ea00bc011002d1446008851091db) (ReplayFast.packedGroup 6 0x213c94084d6982f082c1674c07927e067404c4c058cc61872352c6a10d4a24f25e6d527179902ee05d8016853b0a7426a4be18e4e2f840a94bf1843a0aba37fc061130623ca09ac2dd0c12020c03d83d308ba260c603891b00a204bc71f8b2f026902e60bb8ca50de6180437f808508be05dc4c18d79121e0cdc80880b88f8f088c1178185180a238c2108bf1179a117c0bb894f08461f1a602c2230a6208bc0d78185010601ec1e9845d0b72301422f8587179a245c4a78a4b084603440504c1186da3c5a606cbf1059d302e2c185b28a97152c343865903590fb603088f2804f0fb42228026980f246c2dd812e980b0b7448d812f055e1bec35286a10a22261c2ab4c018d4e3e825fbc1530b061aa2138c2712a2a54748054bf184460abc07e80f912512fae1e3806297cb03e40978097055d2f6616f815502ba108428c93f317b12f862a683390cb623f25edd23d26a52f6615782ce97a716ec22e476f8c1200cc3b744658e4e11925e6c2cf251e1cba471c6f111c52ebe212948296ef1b2c5bb4ba18cba054a5cfc26f0d0d2aa65548016973b19641378c9697331c941cc4b8d8dde115a5c5c66308b9105e20b86f6970b1bdc20d919a96ff283c32f85108c1b183422f4b7d81324b1a5bbc6d102a52dd69fb8e908cc3153419b465d8cc219742884b7381fe12125b8c1d70a0e086a5b7c58f02a52d66816900c96ab3ff495e4b4987da02825a2cfe31fd60cfc7f24b43974607ca599c5890a212cc600680d4965f112c22e429d853a04ba595ce5129dd2c3e36486cf02a51a0e33f868302a52bc6495812e94ff003c47889a2864b1744482832503ad298622f83ed017610da52bc15512361352527d1f108b929362c185b89497005c487805094931be43858602944b09ec22e8ce708bd26562c3873c8aa726547a2916d067e458205ac55301692846007891b05592836841908694070fb41754a0192621a1a4ffc0b7121d27ee2d5906293eb268c37d8c9693e30a0ca1f49ed8e4e0f6a4d6c4c7099211a450849ab84c22cc24d4c19b022e04bc47781ac93471c9436b499da7de50724cdc45326a5266637d86f10d0d265e18f81350981085e03693230532085c4c8c5bb1255263e6428c96931b5144698498b81aa04ba4c4c93102cd23fe00788fe930f112419a49859af206b24c0d29f0b6d25fe0bd808491ff23fc156497d8b0a05924bdc1830359024e049801692ef51ec8714975a3a2178486f496f938226fc4e483a1139925a68718fcf21be3b7c982810d1287250c3bf4961809a04ba4adc03102cd25560a881630109251e1e78678928700643a9874b280124ae04b80d4923b07e49ac48e9a4b623a2483c6b70a8923d60c588e59226005c04b812e917f006c5e6430386060c1c864489780620b3a3a3d49306761d1a0a4c149059d219e15a8a1888fb11f4470485785ca2caa152c2a503b11f6601b895a8f8f021492680a1121d1efe07c80168f5f3b6485d837321711cd66a78b6c8e1b06642dc4617a72a1fe4302448da7821f1c86c836d21850be61e9922685ab0f3c9c04295a03a49b4935411382ee0a62076c35d0d46044c1dc40a984160af417c40398d2a05bc2708845105a225c18280ed08d6211c3b187bb10921ecc16a871b190e326414a82930c2e00dc05480a5091a514c919881d00721ebca0e82068e13072c07e938903e91c1629394cc8dff180421044118c22104237bc6f70dfe3eac20a8f8e8dff10242058f928def1efc7d842bf8d3a0afc36c46858e363b149148c5c8c3f012c097456b8d220adc2b5461d84da242a1b3c36706ca163c24145c58a420642013c02712a91536013854c8b07009c2c145a5804e346a2a7c0271a451466013894289b3009c4c244d7804e3daa26ac027117d12560138a008343009c0d04459804e31121eec027284d0f1e013891c8783009c30e43af804e28921ccc02728b10d6601391a8863f009c6c2431b804e317a18ac0270c3d0a6601393fa8373009c4834099804e02620c1c0270a9d059e01388f482cb009c90d408f804e023a0a9c0270e1904be01381668167009c30e83ae810f0b3425f86dd24324bcc393835880cb006c00c8f3e804f0c7c0a98065004e136467992c3067a31a2032c153004e135c26a84d9067a0d0c043833500ca12546d08e230a46106c91d86850fb635ec4398e9b199a3832043c4d909ae0cd40138153067a13541c1836d1c3a38fc7014027810e135c22b815300ca381c03f84d909ae0cd419f8c1707ba380c1bc8519063e33cc010812f004e101c21183c11c4638343ea87df0fb6184404588130eaa21cc60f831b082248dc3828638810f0c7c26b8153025e009c0438c750042398420d80b308463924308845d0cca51040dd8cba810f125426c81530602135403f831f010e05940dc8183053238f461d8c8d1d3e526c00e85231a6e2ebc1b18035036a39cc2ba8d070c22171214cc495063e021c0dc818300fe05940a98299003a0e4445587df0e9a0c54a498c7c862b054c043807f063e125426b81650372060c14c88ab0fb621cc28f831509e227c218ac153010e01fc18f849509b205940dc8183053222ac3ec886b0722147c63b85a48533054c28f830109aa13646208be5248e3074010949b17ee2ebc1b2857b036a30a40178bf10c220a620c1c07f02a60c541bb85790306)))) (q (q (ReplayFast.packedGroup 6 0x261430240b98b0a009c52780b88dff099c2b2ca8715fa2b6c0788aee817302e43028027077633b47d281bf241a36a42c292db14921cbc44880fd0e1e04d41edc0af138904d61dd889100f6020c09a817105de245c09780c126e20ac44c1413593a2271c52b894d0fd503f696d8a4907b619848b140b98b0a009c05c81bf149e14c42dc858907a601fc2fc86010776009c397889108be04d43e3890118c602bc0b882ee8173161401381bf149e009c2c2872f0172271438680ae817316140138da90a62159437c86f50e5e2244471870d0636117401c817105de05dc05c80770dfd00e62c2802708ba238c39789d1061e05dc71b80fd1ae500ce0b8803311fe2ac45168af90f3e4bd4159849100711c36386899505cd04e6013872f13a20c3c09c817701f9159662985648b0b15c4013858513e125be041807b025d16162c28d790e56296c0d645858ae2009c0df8add00f601fc04183d314821cac39789f105061c342c48585073225bc4e88a83157a2b5c57f8a990e2e031c13083a126e22bac22982b11a320ad432b8997155525be4b78ab5151a29dc1d091fd157125be391817514ae25bc1308a73152203c48fe8a9492df47f44b74a578e463fd41588a111202295c14cc29926f129061dd872b004e15c45204add8e562906141860883571c9c0cd8117030e06aa51ecd731a461a6c4f0cb7f02a5009e0d98026831f54f40c748ff9a962b02402d21915e51cd600785ff0ada31d2356c73d194a4dd4997466d85be1c9c5d08606869727044e286ad13a9009e0de8026856f0adc33641699a9605a45698a2d15ba2ac41598fc682d3543450e8a1f14320ad47e34033a832543445c8a18804f4bc40138169029605440bd808302ee09b462d8032861f0d2c4e2403391c6181412f8d7900660c3c35782ef05ce1cf44a68bf111fd1abe4e289d10697341c696430f861e0bbc6ae83c915a22a3c5598a3d0fad0c3e4e289d113c234b2019c61700660c3a013c26d004d03f66348ca4804f4bc401383bb07a601fc03d827b01fa1bf4385803104be09dc402825f0e6a0d2c35789010e3a02ba07ec07b07a60eec12f80fd0e4e180c52093ff0e6a26c418f80af04c60b7468d4263a7fe098c48d8d1b94ae2bf454c8b370fad295e3918ff51f7e53a2131c12f0182038c194875715fa2a643d8826324ee2cdc1018d8e863f4ffc4e489c513a20454a6f869b0562278416e8a1114ae0c7a520c0fd059a260e631845e81fb01ec03f83d30776097c07e8a4925b6180c2d0870f0e6a2014357c25f122e0d2c09780c112021abc55e8aab15fe0ad49b84901938a274468d8d3681fb0f4c07e46afa8061abc58240fd8776097c13b80fd100b26c440282ef85de031c54c8a8d12022a7a402c9c513a2341c69b42ef81c61d643e580af0e3a0ca468c82ee81fb09dc4c1807b00fe245c22e845f18c602f410e82c1129e4e0c21184bb1c7e03f452585bb01411cd647c88bd123e20144814027a5e209ec6ab860518d24e5439a860518d2384c9ca93f300ee28fc471825f26fe182417386f90e4e260c6bc833708ba009c37f8451018205542438bf1055a154c96f8a41280635ce08a89c498d3181439e85cb265e18249ba86f91af231a26abc27b010a32946ab4d5d957a2bf454c8d190fad355e21086170e6a28fc30286090e4e260c6bc890f066e280a6a7ca83150e1ab45394d199a322af26a4d4510aaa32946348cec9a7b2acc569950d1439293617390a093ff1cf444e92268e6b002c39a467d801e27fc11d40338e56002c01986090c0e19f45264d379a3e378499b4d2d9a3e271c1e493369a570c849324d2994560ae4582459585661652692c76d15f904564df89d1138e27244e7872302ea04524cbc997257d348e67989d08533030406382991f8a2a7a68fc9d7094a271a68dc9d7056a270a68cd54715fd343605b80168e3b1c7438b8b0493c327844d74d0793ae0ae44d74cf382ea1c8c4e689bf01e22722677cac115b6537c57e4cbb99762712673cacd26fa2aca63ec91718f933964c5812f09b252d2671d41f032524ce4998655192d060e08b8182999f153419c4ccd860a39aa65ec173138932ee0558a1a9973462c9588f0a995b003c654c9170261324e07f8480973f245c26c43e784160f9a12ec2df11de005c097809b04b92bc607f84c494b719645cf436f87120dbc1c08f0685370a6c57840bf811e02fa24bc967170e2dec24b8a5092cf296c4b3499f84ce267a32fc65f0aad32367e59141070a3bd207ec051122e03f416742af859e082c1574c878482117263ec91b059d0dae02680ff06d531ee8d3918f067e47523b0d0590ec24132246c0450919261e4c3812e875f26648fe83ae98ef088c114825881f3012c0eb81d501f2173449c41ab83562e8263ac7270dad31ce7728ed9067e3b6a637c33f216531a603b807d254a1cf419c86ff265d318e041807f001e245ca034a578b5a003c52b9383025e2d9c3dc892b0cbe23f25d0c5ad0b5e23c45d0430f861e1cd49554c5f848232d2461c7271185316e39380310c112f3695285cb00de4d4c5f68be10a322f32624c19b022e06b4672897a988b1ebc1c2836d1db931060da8fa4983b01f460e4c3b888e0ec2617c5290b712fc65f882ce985305dc1674c238096075a610c58316d1302e2948c0a983b01dc0478016909f) (ReplayFast.packedGroup 6 0xe0c5eb436da27e0db48a2433da13a426c19e90a086df0e3486f4207978e1eb4103434b84b255c4477431f807246cc7908379231500e61b78038861f103420b919485f30be4773932d1dbd0be617c90bb0722438a17cc38b070a430a177c01b29410b46ab8892e83cf32340f383891dd9056e0ad89f6855b098459c409b813604ba14ccc6b10e24922131cd6907222fe2121c00f121d09067f08ff509120eec39f41e7991a449a0ecc91b01f904e600b85bb0132114208ac37f0fb1044e0b989e481f7122453480fb005503f602581d881f3466c5c291930ded00ae52f802a8173422c26340af81321692015c02b0942128c52a4087990230aa01cccb925623042019c4892aba29a2013c0270e5e00cc39380b9010e00e444882df01f2159c01880af0ada19b40a983bb07a6198c120804d055a05cc07e8ac114ee2ae455a871b01e103f60b987230dfd02be45e892d04ce240a01cc087017200cc393802700720b7c05785fb171655c42b6815281f3069c97840af807202e404380330e4e009c39780af0c0e0be40058a4c815f159c2fb81ab0cda47c400788bd125a240c48a82b107dd00e605c80870ab200cc013872f01f20eec1e985ff0072044c057856d02e231d41588cef1fea27f454c40f98066230c01980870bee02e42b38559004e1cbc01c811301fa0b9c6d280f881fb021c2fb80b90ace00cc356845d02a203f2089c00f11f224b448182b10fad021e05c8033004e1cbc043889118b611941e98114810f02e40198727004e021c08983d3022a180c8a58c5f08b904566d482df0e4e16bc2d685f9174219740d591f1066a155a089cc5b0065021e05c80330e4e009c6d4808705c2173497892ff035203e607e845c810f00cc39380870336045c07c92db12f503e60198c5b010e009c6d480b901f2117a07ec5af0e4e23f44788a0e81f3009c39780b9077600cc39383d30336045c2d785ad0bf203e40578171010601ec6248c6304c503e651e89c4810f02e40198c5b004e0eec1e98da90e4e1cbc0df920d010601ec1ed80fd0bf2021c0b880f902262a0c54c8ad70742031c57580e30cbe1d5c1908bdc82271c8c9c093791f7e21148e08a7315221ffc695865e81f317e42d7872711fa0cdc478845d0c1a283c32d83eb02be1142043c033004e1cbc05c83db022a0c7c043845e817300cc01385711b5224cc4f8403380664bc4013872f01f202e40d38890817300cc05c81b525e102e601992f1034e03e401992f1033601b437180270e5e04e41dd83d308ba117c1ed811302e21c741dd808300fe0bbc05c891715fa2a64a0382b103cd044e019806d0dc6009c39789d11a5a240408982b10e1216ea09cc03325e2009c30b813928a20e7a09cc0f90066009c22e845f11c64c7c397873d191238dc4d886af1aba04e417740f98ae200cc39585cd004e18243018bdf0b7226648fe8531073201b498f82e1004e020c07c8ce4848351442a491f1066501364e88afd04ce2af2019c04d0b0a00cc013816988ba06d48f84139879234f209ac1b523e25152026c58500661564013872f007201341dd8891010601ec1ed871d02e20bbc05c8afd02722a6205cc2991fe9013601981b50172185c2c280270e5e224401985db026a0b9c89190a1228a411422f840703764b0c7f4912f004601342fa9075129a44e209ac0270e5e161401985590072224439e894d026a4284822907507b607746a74135a7ea04d409cc9570d0a2af209aca9907922a3a05cc585004e1cbc44880330bb617f4617852913fe162417390751b4a42842c1845d088e44bc02681b5208901360ee82d0807322444e88039069500ce013872f0b0a00cc1dd83d30172514409a82ad02d250dc0cd8117030e3e94041807b035e04e40268abd158629dc5598ab502e61c5427280f1108a2ae43ff80d304824e7422f89d906920272026c71d02e2099c568856501a60904026861c82730ab430e8139157a2b0c53b8ab3156a05cc38a84e526f2211406087ff115e090a09cc17102722bf45668ad72a262bac0698241009b117c4ec812f009a027209ac03307760f4c2c280270e5e05a496d80b90336045c0c38c4107b606b438e84f5240604d20b4c585006602e41e980270c0217e40b4411393a20c3c089890082d335e4a28819b022e05a40d642ad938a35cc3c88d2284a30cfc8a6416998a6117442a86632a4e2fda09cc71d1fea4e9c15880a30dda08c41058168806702e438685850c0a165c51f88e30336045c0c380270e5e00cc09c8251055a2af45618ab302e61c5427284a5108e1874444806b0a32286c3608aa10f86082c5ec8258855b165c0cd8117030e009c38e817104ce2c1457e8ad1094a22e455795270f862f342b242518b0a165c0cd8117030e009c39789c513a2275c68f871d1172270ca9387c3179a33ca09cc03927ea099c128403993a20f244e34033817206bc30b870d0b0a18142cb8a3f11c6066c08b8187004e1cbc2ed8139228642847f4912308be1dbc5f380390e1e1dec3d0839f067e0804a288d490e7a2f34634814b02ee25341568032827302e40d786170c0a1c342c28597147e238c0cd8117030e009c397813905ce01bc39e92a50b962f346348519129a161c57883210c120ab4387803304a32af41e48ab28067061c30e825106be18640198acd1a32323488e470d8172)) (q (ReplayFast.packedGroup 6 0x2b764b5845093cb01d44f24887910e2b748cf851d23392b7628a851723412b6e03f83390f3e141449d4ad79f863eec0ee8fce9563253401882c307722abe0e984ff0ccd2aa624c90de91e323c41bf918494b329647868f37071a3cc252cca59233a0e3c8f34a5987260e448cb43a187422ae2351caf314b22b3223fd433257a075c351847e878b0f1459a47cd8ac21f3225bc10d096d126e24d8bb6897712ec0994a838702430a536c0a724f129ae57d8b0113a6460c54d4a55834e4f8a3d6ca551395171e2e387ad01f1102620a840921d529965448a1514ea0adc5414a51956e3fd45714183830606b22b6c30d0ad912662c28a6914a229b424c8a64935b131c07f89ac937b439c20790f09373299c5354983937a26e2492c9831ef90c960c483248b0b161449243ef804e16d2137c26f07dd196e371865a8beb1b8c2fa41ef8b1a07ba52fc18b012525c60c48b32924f009c4b84711804e249a338c7110ce114660098c068a070994281421780c2085a019c2df0a3100ae019802a875f11f41d74325864a23224d4c1871351297643984ea846b028c11a472995fa0adc557462182aa0574310430d861a1ca252cc49b144d1ee62c487b92705295e4e2876d13a1269e546876d153101260248b31134d29565718a9329de2b9a529cbd5129907be0f788ba8093131402489a69493069c8f846c38d8642ba4b5c6f312d528fe2a7921c924b249451f4a4382c61c2c908405181e6014251ed2110766174c19c487790ee006400f8eba90ef3d0c00d8ea6861b28f418644db89b60ee2153c2a710ee401c28b9002815f111422180ae8c2f006c30b49d9805a2762143cf2120320a1c8424a41a17633c47e74a35a2b633c47f840478096011a517c44908b927660ee86da936727645ad456d946a290c4d98a5308ca28ba19acbed263a15b203ad34300ea0cd22b6d2510ad928fe5c9849b177528f608781111d4d283e2dd811c94032f54a3249ff83362caa4fecea706f23e5a4f8d0bd218a102c85f49e5a63a322436f4967831206a40f6898889271c74366896a84ab259c249825493b32c640fc8b8e8adb4c74a2893250ad926d64da933121bd26d667b8ed907023b7a1dbc3b700e6269a178c6f505e1265e04b8494918b1bcc462499588821172487ccdf121d047608e8119025d151e2a3854e8c4301442dd4497805239742078e4485531f3446342a790ee149428d919e84ab259c12a8496852f373414b82a9054e1884a684493892e124c2558a64930b47248e9840f2315260e75283791f0125ae37d87030e0e2782262c5870989255e7f98f41021a3ada478c37907224712243c469090d1b5e47886d6808f04bc02380168947128c6bf461f808e187a4a9c5a724b617120a0cc01129a05024a0c8c1066524be59d826116c5245613282671649243e1d3812e86630cc422b47bf86721efa485c9af04c2285a0adc15b16b5241e48389d08c7b0a8c31e4907957a24061308a9891ff23bc22e41e382e6078a47ec35f00a10126024812e91db23b447e838f0722453a47ecef9071a3bd247cc431099123de218823a91df47c444848eda256449c1c98eec91d308cc9cd823a8d531484474819286db0db4895904f224518f62c886a8815f02bc0974637812e086a275c63d09d618da463c171069922c62e0887883cf079c64691228f7f24441d847af85520aac0e587be85e70d341798ad5177d16a62e08b14863f22c42d48a5923320e2c785403980720c7c46387ae84ab095452e48e395d22adc15c8a20918f0e3c6ed45fd82aa17f2461c01f120d22e607f84869103003c091860a84bb196412e485588fa025c11a411f823e046c09747d9803e333204dc0d9012f025c04d46f7804e16da187c0270e3a16da07cc0f90dee106418746878f4207ea23ec7070df21a1a07bc0f708f91cfe89d88c70e7e0dd4778447d897614fa057c47d015d1c363868ed912a642fa386c70d071a0e3c773470da1de0e4477140a78e1a029a396c2db00161cb22c5c58b16dd1f1e037897e87ff11c41ff461d8c3a008400e8ea08f5f3c241be91808f5b002c2a7479f866a0ce42e988088f23059c587800e8e5b2c3c94f42738e5a1964139476f87260dec76e46ff8dfe25323afcedf21a60df486f474f98060e446d8473fa2763bb239eccdd08211cbe668874f08211cae3928a008e5345ac790810b1f391c9e9fb89fa8e1b1c349d18ee6890b03fc242805115511c361bb870c86e70dcc765837920a11c76018854e8e1b0dfc76c4709a63a4af436f43ef8cb20fba37fd3f70b550a7e11d8c17046d03f60a9878d053d03d607a80fc8ddb2b444e38ab3052a2b32357c90f12fd1ab637e86271221197e25489b48cbb1404202465b920a07da30eced900323d5a30bc02d0db5182649f86268c0f294c5ae8b8f2a1a2e5a1f8c50707e109ce1398e688bfb053409545fb84ce255a2fac26d0ebd173603588ec80231b8c008446582e211922d2c00f0dd900e61dd80388b0b129c4b54571a88625022b6c6e311ed15960b7929c81db173c076407180e21c2215fc729057d155e238842909ee0da400684f90805060e0cd818289c7133c27145498e324f62232c5c11101105e0138fbc881b0f3c66d43efaae2242a1b9d04b20920dcc76443eb988a1ebc86983791dbd0f6e6948ac087a70864155436d86da) (q (ReplayFast.packedGroup 6 0x4f9c4d880270142062c52f893b008211642438b71164a269c3c480c101ba2edc0e140d58bda43947e790bb06124372050c07d00ee023c0dc86651bf203541e38c1d0f262b5c050905a85db1994014821f01b239746c080230c4a125c473421380fa01dc029819d11ea08da050c52503221df4439863928961844888409b815a06ec0de806100fa01dc029826f0126527c08d819d046e04bc0c589908127003c11d80930465004e1098053015a06ec009809b0e16290c0ce83d1127622042299454813706f40da80ad0ad2084c009809b1bf201f40379015002e003c33d80a113be1a4c08f898b17ae11141fa8f1308390a1e00782b112da252c46587c112c5028692e800e813701f4029818b01b2405400b4013842601f4029806f013606ec037821300fa00340298519015a15bc009828707a251542dd8453190a20241768917016e0282176c0ad0d0201bc03e800d002606ec02985190cca06f4176870100520674313893d06ba186459c42ed80fa004c097858b15e10a1e38182ed0d59084e056856f04260034009828712220da410a83f286d3004c488870308ae0fe410a86ac850f02b44aa82130026003440482870a0e135c34f8368850f2554404893d0b1e135a109c1bd037602b42b493e70ade06d49f1836d002e230449e8485091a005c460893127ce01bc0428177050e0b3c10986a10c4e189411b428780de02140bb924d004e2d9c1e4846f0b9a0d7c2638499063e0a1a246c017118224c44aa895a890b23044988955004e256c2d8436d9206142c01385b50f2624243c382f885fb2c645b880ab16490b460148cf1043d0aee678852520e607a47764169a14e426c7e48ed5213e008c91740ad8ff2009c40881b503762da4242816903b64f8c036878d1a6217c400590c721c63f3c81c90bb1afa008c3c180ac82d31214013881116d21fe444c81b5037606f42ac83c9057601dc03e81691aaa117c22e840707da2904246806282d315641688ad1138e2b343428169151d0b460058027102215640de81bb036a22643fc8b69090a0aec626807d00ee0f24168836d05b611ec49082fd0d261bc40978169058e018c022803f16624b0c9b384c70ec23e7a1b6c1b5037a23fa168cda506da011422e88f3265d0aee01383c905760b448299063179211744bf88ee85a32dfc56889c7159a1abc0bd82fd0d0a003437982d1151d0aee17c82bb14811216013881116d21fe45e081bb037a01fc03d8083090a19c4053870d219a068c6439245112208ec11b82db057a18da338c48507761bb424281b5004e0f549f1808300f601fc4088b690ff206ec0de82db08f6248417e86f50ce23b9c8618fd70a4e07a4835894d053a28bc7b34671804e2ef40138ad1138e2b3c53c817305ed12160da802707aa4f8c1dd81bd0ab212145e38ad1138e2b3c53c8acd12421a1480e82d90b8213345698a8f109221149bd91f1112a2b243228670890b06d401383d527c6020c03d807f077620445b487f9113206f42ac886105b60b8c23d892105fa1bcc15e82c7090a074c04e81a308ba04e41af849913de423482e8687235927be0138865177a2d3442487ed068e0d141c88ed30d0e3b32242c02710220f544308083037a0bf437986f1124211ec16d81b527c601ec03f8899057a0b1c0e984c7090a0d7c0d1813908b905a60de81688d0f150c016868690c306d401383d527c6020c03f881116d21fe40de89a716e221844f788ff13e70eec0b9848909be21243ac87eb2826030448749ef91fe23b2430c2df005222443a743a1956a29dc1d08a8c841f009c430826113a626fc10789c890c32a6c5488a73041f2174430939c80af006c1078056900727cc4ee880313dd2f7e8318ff7004e1e244e38ab3151e098419e48d79632235a3b0c76112ef463c8c0837b23151d865f387770f062f748d390890ec225dc6be4bdd871a371a5ecc25f27852f5e22480d497ab28e46a14aa5821a3b82023caa50892011a5e6c1151dc52aa6036878d07e6196a38dc71b15512cde1e78b36978f009c3c486ec977f07540e8859128ad090e572856115cd04c60bb8131016e090a554c71f1601295e0058aa8934f2af4a6d8afa9073240c3c3c1f90e211a1e93081dd0d0e1e1a281c83924050f261e485028d2b3c8c80d869523a90f261e483cb15f5140e56683cf159d078e12f826d03c50bce513937d1435078e01389a71776295c0f182f302e22af2179cbbb03c6140c55e87cb05e52eee6928ac095132a1c5608ad1160228ac43288a894cf2a2456181f9160526e6ab08abe893726e4533849a943f28e44f58a1f166e0f346c94bb7894e1a8a592cb2514352e869338bea9677009c59d463d862a18f40a94b85850a2b0a5bfc02700161e343c44b71804e53923c4cab30f122b3a28ac1f9142a0acc53a44438a3a145487a41a58a7a0692185c54f0986110c1854b6f997607e46324b3b80162adc572878d03f229f2121c1270486047259cc1170e02056424182551b56361c7318e8711c308fc73e42a5809623842c882a487ef0fdc1854695822a46d2328c5c10ca1138e34a84e29667009c1ea4b25aac628a258cd53315c9235e5748ab715c2235c5104aa5830e005a51bc4a9146d287e55a8a1f05662a9258ac52907aa49bca5b83b895f32b8c9be8ab695df2bec2b08afc8543012c04b82a116e1) (ReplayFast.packedGroup 6 0x20c03d80ad27ce06f4050809b02ea32f2050d3e713a22af40508900813706d4013801307aa01fc03283a5010601ec056856f0ad206f404d80a10e1a12241d283bb0ab2009c26f867b0d0221243f6834704c605942c58ba708ee053c4878b310d2e114c260409b836a009c00983d527c601941d28041010601ec1dd80ad0ade15a40de85590136028616f882f1bf209741b0893d0d020c5204dd3e716e2009c0438a77157e1704a768e6d1092167c3f68ac3068e29fc16186b507220e341588dca810f070c0fc8c4680cb06d4013801307aa4f8c020807f015a4f9c0de855900ca029c00589a716e23d9c0b98321026a168c1094065804e02b42b7856900ca021c034d2c512fa01a2043c065004e004c03d80ad0e4a2da458a8c850b050196056856f004e18b437b802700260f543858f6728aa019403f8159005202b4525845301360fdc2618255010d026e009807f016e4e1a032c027002601fc056856f00ca00a4a3b8cb10127327462c8c1880cb06240da802700260f54056856f0ad2026c032870312b601fc01392c50016029a032c1b5015a15a42b78013004e0f5404d8189010601ec03f81bd01fa5154642813502ce035404e89ad11e6245c0068bd71a110106009807f015a15bc2b481b5037a019c02080650126026e0d1874901f9024e04980270e7e1fac4b886530e3a0fc2049c029180651dc1bc8da280cb0104009807f037606f403281170052300c64f8d151a8207741bc81c71b4600b40d18d9e80cb01040098067036a4f8c0de80ad010601fc9f380270126019486687eb11da269c5b889f30d02162a032c065012602b401386811815024e33d80ac80cb01040098067037a02b42b4856f00fe009c33d80650fd623b41d28b77001e059a032c725184101060de81b500ce010409a8013034602b4642914b072e06ec2b4856f00fe0eec9f380270d020a1c5bf8d4102d2059c60540418126004c0da81bd037602b403f93e7008200bc032809a8127019c07d80930e1651dc7b34093814206f40da80ad0ad215bc009807f00ce03ec0498be70efe1d2c678802303124f8c041807b01fa24442e783a503b2342437e8703080e115c09c8445005e38b48fb8627100e016477a82250982124c53f40939dda006c07e83a5224222fc3a5877f0126064a07ec1891ece013c2c992d71402322400b89310d4208641fd40fb814206240098067036a4f8c1cb81bd015a15a42b7807f004e452c64281a301f600a4776912102ce006c91780d5225503ee0d180ad190a452c190818900fe0eec2b793e70ad206f42ac852717ce008c3bf874b068a1fbc42580fb18061a0433382a512dd03ee013938d00b222fc081802f213e368c4d880171366059c07d84de81ab0fc44b840a1836a02b49f381bd0376026e5bf8fc880cf2ccc00940658126019c1778ece808301fc020808300f6019404980671a2a3b3c83c808f271a0aec00b8103080e182a033c1e91daa3bb47638eef0046150c4ec4065810601ec64f8fc91f723f0404781dd0f26005a020c0411f923ad47dc8fe51f820194a498543005a0bec930404180ce024c0f4804081271494293912c80cf41e47a6924f20e501067768efb249e3a8a015caa908ad004e0da81bb037a009c00992c3008200ac03380930be2451c850912f208a3fa4779852503f2150c30b4093805606f40dd81b5015a004c961804112aa4f9c0138973228e428489790451fd23bcc89185250a862f9c343802d00361dfc83a86db0e96076c04d80930cf61a0446480fc813700bc027897900b1019e01581bd037606d40568013008215bc9f380270136019c4b990a11fd2448c100953d17cd026e9f380270dc61e347fb92a1120a1c0c37e803102ee028402789790c0d019e01581bd015a004c9f38027013603540338b712141035601581bd037606d405680130082108412d8955249a15bc9f38569004e035410782b1137227ac0078093006226240e792c0841f1c8c7fa9371018e19e206ac177010a01ac33e82b11fea09049218d0c813700ac05681bd00264b0c9f38027134e0cf2015c1bd037606d405680130082108412d93e70ab2009c015859701aa3fdc14483ab05122af4144809b041e0ac44e8826102e22cd458685bf12390a2604d821505da083c184826126f60a242e08b0a841f024c2e68349041d0c260ba82b113922dc499442ed938a4dec14485a8842b009c109cabf0387009c407409b804e019c4b98261128e009c03382610135035601580ad008225542b78569004e06244b8865312b60fc204dc3c5137500ae0de81b5015a004c96180410842096c9f3809b13f616ac0ad867b015a06ec9618421004e17c43408189037a06d412d89550ade4f9c2b4855912b61e3c01586fd0b2211a43c6893d0c7a0f7411b8803165a028c5ac402b815a15bc2b4818912aa256c0dd80270be24f9c0de84d70b1a105c49e85d902ee02840e589ad005649e4167916a8143005c99d82150c11026e2b793e70ad2108412d8bdf004e2554286884e8083026c03e807700a6004c056856f27ce15a40da81bb037a0b9c050819d046e084c0c580970082011465080d5090e0674013867b12b6131c24c8985086e235a06ac237031619ec5d0895b053d0286173862500ee01f402982ed017e101c33280d508a601dc03e80bf080e06e47fb808f0146))))) (q (q (q (ReplayFast.packedGroup 6 0xf162f08f64876f0e8c59943b1a72a1812139c34300263ed2048c1af1e9606dc7bd802707620f1404883b7157d02467088273153608fc04843c5836e004c1d880271eca3ed42f08fb7272a3e4c19f8f95190a325c2db43b7876206bc7a581b71ef6009c7b282e51f16002c0488223047e37e454d81f90f1a29ca1d8c1af036e009c7b2800b00263ed41d885e10ac21e3409a8784876707e456043b19ef6274c5808265149e2a6a153cf9b129a3d420abce2d18860ee437d8156834b14a44a485730a8e373a003c1a5000e28d48ad916506f23bf20d2cf8d1e8627f46784007854e001c75d8f271e3e3c2439e8192800f0a9c003901f1ffe1cbc80b40078326328c3bb800701161e0c82a81a523950eae2d79202873324c422e43818266053a1b6c0650d462edc94143699de604347b84361967a09845b2434588fa2242168cd6b081e356205bc0b7024a018c10fc00d297102de029920f01b200a405b821f00460b446b58d3f1abe105443e8cf10efa0dd44398d5109162a5c35d8d4285a30b4405b8117033608ac00981be85a30b4490780271b8a014c06c8d871d0e1be438086d9290a16dc6978e810d720d12168c02705c20b6c4d3920f00520b441c6838105b60b840138053016e087c37c87010db20b7c1b084a7093e2c7405e8983147628c4523846514e10b469078053016e0364168840703ca117a1b0c4a1094a33c21a2c11705ba0b841b040b7868a5214029920f01b2045c38082dd0df20b84116822f0db202dc6a08db31b2e34546b786bb06c307741408b12816f521408b82dd05be02dc6b58d3f1a1e350c11f82810d762c8205bd485022e0b7c16d8361047e02dc0ee8d391a2e1aec42b43619ae238a468940b785be0b8416d8b11160e2c3425280b6868b52146978d5f045a08bc6d58e291b890cf60098308862b004ca55896e861301f403b94ab017d01a62948dcf00d10bee66c8c23025507be1d881ef07650bde5cf80be85e7006ca4942ef8b0e257a16bc16b02da2712169c2d705a62a32176c18b28ee013c4724253830e025c1298961002d0aee48d92c085532cc430f42a58c2233ea151d35327ee06b2149c3b71c7d04d69f3847b12422f2c15e81348513034c19a4287884e4b3212ec55104ad096e2ef8e3884ab196464b42418da61bda11ac10d00c9084e2388c88841f114c3cf41e993c2333a0ecc037163e21c49cb41cf801e1c942b4856f0dad071e3798bac8357148467141a3888e333a0b2c6d502ca1a6434b893c832f009c324878882d337c418b416793e210244de416593321b520adc01b1a0a065a0a7c0cb00c904e6474823304220a8c47d413580ca1ca458240fd895e129c57f40fb8bae0ed464481f4815b049405f409b89121752032c9af144e01945168715004e28a41e7900d109621ec4238889108a05cc26688df11b603f412f809b27ce53845a9847b14561bcc50a82b1057a158493985c1143217ac50b94490d2216642ce86450c86190433488ad14461dd427992ad1442034c3c0873b14d2123c63b85c507be0fa4812409b81fa097c0568a2700ca28b438a802714520f3c80688510fa2026c50d80fb164a242c51581138cb24f4207ec0ad144e01945168715004e28a41e7900d10a21f4442487b302e6026c07e8a1b01f62c945b58a2b0f1a0ac413d819b034e285c0638b291042080c11a40fd944e01945168715004e28a41e7900d108a1eec42488950eb205cc9f38277145611ec2b0927311a60ac415e8677142e288c50c86e9247a080c149813d01c502b65138065145a1c540138a29079e403442887d101fa286c05688c681fb009c5148a2702e64f9c5a98a2b05ee2852056c25f144e01945168715004e28a41e7900d10a21f4446e8a1b05e603ec48582b1056a28ac32c8a190f861bc4033c6a514b5019603293ff14350196513809b11ba0b8c07e80651456044c2ac806727021db47fa8849015a0ac444a85670e6a14243368a168227019c0328a2b01fa289c3b688eb1446044c9398a16816b184c04480b482270b8c04d826d0bea47c459281ab13d9019607e806508a6288c03388eb144d03f604d88dd04ce242c51580df81fa2e62032c45f144e01949dd8a27004e28a438f900d10a21f4404d88dd143603ec515872501be27a4485839901fb1a5c34c893d1739037e513802714521c7c04d8b250f1a069c50b80df1f7d03ee50d8a29144e1584056926a81bf242c9f38a1a81ab522c78740ad94521c6404d8b250f1a066c0d388b3142d028613382a8813726bc5138027145201940b9871f00161bf42de870329da21e4425859710f617cc2ac809b14564f9c50d82f30eda0ac412f890b13ea1f0c4338a2c8137002c37a829529c2286a033ca2700cb28741e68027145101060b9861501bd004e056856f2406004c05693e700ca2aca009c01300ca2b32009c0410142019400983bb015a4f9c0da85590e46026c806884b10f6035403383bb16fe25442de878d14f103560328027159d026e39183bb0136019c4e68577064627249f189dc80cf0eec07d404180ca010400983bb015a4f9c0da81bd0ab247c403393e302b602dc06a80fb90ba21fc426938081ab009c4d589f8816f2c2413089dc8143019405693e701422d6c0b889f6814305d4089409b804e27e2032c02700ca49bc013801307aa01941d281b50082) (ReplayFast.packedGroup 6 0xb741708263198a024ca32831302b603645fe8c3717e618ec61e415b85c20b740499465072234d471481bd0e9d04ae095811703360b6c5bf412b833e0d44014811705ba05440ac82df05c2350c68794651aa24e0ca4281d303a235a45fc85750a0e003428f821b1a7e076411f8d4102b604ac178806482b70b7416d822d1936056c9a682b90509076616e82df05b62a2c54682b3056a07620cfc19f078a06ec6b2419f85ee0d4408b815102b20b840ce8053025601940cf82f085ef0d4401482db016e0ed41e28c9b17f22f9c01a877f0e964e5c08182f6876b045c1a883b5044e045c16e82df1a8634fc0db82811a8208fc54542f185e2313a1e2c117076b07743e243999fea269a1a8c01306a20e641178cc887330d4408b819b031a1ef21a8c35100a600a4641839919922f9c3bf87dd1d26493c4668cc5048239ea1ccc2df05b606dc1a28dac86a3359408b82df05c203646188d8b016e52140ce8d3303ba29cc11f81b71b590cb620d8892821f043c032431d816e0672185c01300d636a400b410f821e3e2475781111f5d0bf622082fc860b206c1db8dbe85fb108c1ff800d07f9081620d8204821f0bf4087810b1e650bf6781810d22ed081629180890c26081217bc2dd17a90bc60858d4285b3009c17e42d3a57a25341f08b7483931ae428e857b099621a43c587a50c26072206ac0d529e50b16a4e84f513cd0afe3088c1e854f0a9c1c5839304320c6415f852b29890afe21791ce854f0a9c9068ec08577155c214831c832b14840ca42a7857e0c6479c888f054e109479542a78efa21cc3089225085e3cc210cc21906ee0dfc15382bb1e190afe9078eac854f08641bb82bb054d010e021925c857721d415d852102fa08641bb837b0af20c148cb8319241e101c21294c71f5a476c8f4801f111e085c308877706a2214c409873107c610e4196850323550aee10c837706f60aec8cb920d204d0aee43a821906ee0dfc78682a786e201fc8c6421984323c641c991bf0b2e21d44784219843201fc8da42a38992130c22f8c250e4a2ddc4a24219979e0c645e78387085e46fa10bcb4f09cd07b6013940c83c702dc60e41b9801e0aea0d1c2dd17c905161c18bdc827302dc22c40fb816e06e201cc4a1007101ce03993b6800f009c00340f582ee0fb203ac0eb0e260b6415b92330bca077c938403982e62352008c083001e32a467085a4800f16dc9ca8011000e01b407d800b03ee069c0d9892105a603d40328075027218fc612805b07a21bfc5e1924d03464cac01c814515962b345628aa309c62b3a0d1c6d311ed051616188c4827301b400581f7036624840d381a900260b840c4854f161e325c22f8891073e26344f383b527be10dc027869d14be1eba07dc0110016001c03a806d03ee06cc0d38138802316dc07d81b3000e069c0f68075002204e6599800705c2257409c86c90d9e0b0c58781a30e1103ee008802b000d01d60d7814480b7111c03a402ba7c62cca008c0f50022010c0314011800e16dc17080f50b1206242cb9307136200440e5804f27be0b9c50f90af0d921b4c36788970ebe054c5a181e3184a06bc2978407148100460098007249a16dc03682e1002213d4297802b0bae4fdc52a93e3054603ec4f38447147d00ae4c68b6c8023062400b8e170842493403682e10b12078c008898d1406259c15382191ac600aa008c69d05c2175c02d8b0f07a60042003c5b719624e0c16182170a5e001c9c182bf129a4fcc07a859705e21ee41368221144a3d9c59982e7007215b210bc53109ea004c9c182170f72082c0d681be842f0b0c9c14007800e16240ea804b29fa4e0a0f1c96b0731001e36980f5270625343dc800703c6100477441e3a8f21b4c2188cb108ba14c4187867f0475001ea3c86cd0d8e16240ea897b0da622ec4a693f30872085c2038431084610bc2298b69196214c4187823b0062112c223825f0c3e0ee40bd83d50be221dc0f1800714d62dc441389a6842f51e42c481d5129a03d438e804b0e060c2a07ac589031205dc2db9479042e4fcc07a938311764e1c09782c526464afc218830f0416112c17b42178b6e0f1416685b702ee16240c49405042e1ce21e2c5b728f212fc612871c86830624a19946519250a9e036865a85331f5c54d42738a5e2272121cf7d06863e1a0c9c1930e421c5c5cb419396ba1c4c5af40918aaa06fa02dd3e30aaa4fda02cc05906823e8a02cc05b1f26064c7db80590722024202cc059012301fc758405980263ed40c98fb701223e6c59983a300b23e52048c1931f6e02447a4805b1f26008c0098fb50a3e0f1414c41938026064c04881bf00b63e4c0138fb51eca002c647833f1f2a4d4c27d84470b6e325c2a785c7086e090a0c9cf650016016c7c980911e92149c011802703261dfc3a5801303663ed4139878d1f4601fc75882a706f252247cd85c32a110a9e0488f4905e622fc153434180b609cc7c9405b8026016c758807f1f464e547db83411f360dc47da85df004e0c644938875084a324c7d88fab08c62e221a0cfb500b63ac4647920309ea13dc27e927f06823e543338af119d5016e9ca8fb710ea3ec41c98fb71f6a009ca078f6480b314ec0488f49260a1dec43587a10efe1d2c3bb87330036009c179805900b63d947a880050bc2517410085ab0b4e27e40738397065d)) (q (ReplayFast.packedGroup 6 0x206dc21923a901c603a8b6c80571b7c0b1401194fa0f1c171879301ca0044015801300e2048c12f80db055a036461292d9192e0d82091c12327c60b9c57c41238026009c0d990a1214a0b9c98e8007214e177c572407185c6009c59d8ae515c6069c1e780711fe900ae0728123036600aa091c2e30776294403880db9492115a038ca9304c2272a008c07102ee01b400893e32a422ccc9504011802205dc03681a701b64a840d981af023e048c07a892b046d036e0d3801100e2039400981b3122e06bc03f817700da04bc1dd80c1059a073411b80a3044a272c57481711136036a112c2ad02ea4e04424875901ba272a0e6c17700da0b8c9a58225078236343118489039a036414182ad267e4e040e09417108a2b849f88aa6839b4cdc571401180e205dc072806d05c6009c1e6801103360f54079812f036606bc060823304062b9454989cb0e4209844d28248802305dc0368b3b2a4234c485592a10022004c63790a880e301b4160807081cb01b417182b1039a0394471807105c6238c0bb806d03e2001c3c685d116760ac4a9092bd05f632b46708a6c839b0ac4036819b034e0f4c0bb83dd07aa073403092a1002606cc0d783bb11d213e41f6872b0f590fb655382b515d10f760cd81a707a60ac4036807180e20f560bb8d0d02be025c00b43d385620b8c01388e314661a745728a9313960984719800713461b74573848915c62cac6bf40e580da1e340f8800701c90d8617183d304c228dc1b043d38cbe2822156c2ad14090f1ea3483c727ce2ada1e6c0130be90f1e5b18b5316350f164b48f5a854709ec64b402980520a8a1e0c0290c6d0ed601493c8817f00a405f42a980520aa2129c02904a501a60148068834b00a40d240ad805202b21d9c0290c3d07a601481e8826300a409840478052011a150c029054101260148048815f00a405743858052283a1acc029173d0476014811c86a300a44cb40978052025a07ac02901e90d160148b7c823f00a408f431d80521e42187c029061d0c6e0148b0e85ef00a44b742f58052278214dc02905350bc6014898a85d700a44c342e980522dda170c02917d50b7e0148be085bb00a433042db80522622059c02901650b46014854c857300a42c142b38052153a14ec02909b10a3601484d4850b00a424a41a180520682131c02919d5093601483c6848700a41e04239805232ba116c02906b1086e014831a813300a404c41ef805222ba0ecc02911e5023e014808e82a700a40a9412f805204ba084c5850211074e10180a302bd07464ea856113a5067e12687b50eba4d6a0acc1711735050e03285951709044e01484d680eb067c13d800b00ea067c0898027138e2a3c063819f001601d40a18acf02b201949f3878d02d62acc0cd872104c22dac3e587b3049a2b24566930308a62b1a0cfc9c7001601d45688027159e1e340cd81a7288e2a3a0cec0290d0505660ac827702b22acc174827b03390566158814308f628e456780651566056439082b915a61a744d1819c8287050c9fc819f159e271c5668ab3151e031c1309076833f4fe403a81a716fd067603a8acf138e2b445bf85610336069c4598a8e828701d400582ff00ea002c56789c7151e2b3456889ff0f1901d6013819d00ea37540324075833a05ec53c89c7159e05ac9ff8ad329c209dc37982f5159a0ac415e84cd0952159455188450d2203ac03a8143018e4f54547419d804e1e220cbc029051a07dc14e4163a8ca136a0a2c145236e0dd48e8415fa4f608e20add3f7129a07ba0a8c15f004e056c0a88f8900fe3a941c883931efa21d47c2415f804e2b3c7aa81511f1217840098f8682a33d540a88027000e26040cb415b87923e0a0acc007032d05460098f87272a3df419f8f7f02a23a944928385076e3e0a0a8d39500fe090c7c1412b8c22104c04587a8822f1bcc50140d981b224544e540d9925e281a05bc77d10e60a92014c02902b202dc0af80d904f60c52014c029022e140c0af87071681045e014811702b202dc03f842f086614fc37c8701272a1b5464a815f01b21c1caa584990a563a047178cc1022a30aa05bc02902c6054408b8085272a02dc3858c9502560b9c908803f24ae480a095c11700521094217840701b232dc72b8e4b1cba31c44618e44822f0c6401440d9a41a00a2049c227037d00a606c8559012600a40958d40805300a40db827b0126036408b8bf91936008c419877f0fba057c3838d6b119a357c9d782eb012600a406c81b7022e2fe464d802310661dfc3ee83431aaa35ac4668d5f275e0edc1688e8b1aa1045e029831c8127024c02980b7033a06dc0138093290a03642ac811705c204ac68a807f03ba36942f48a84812703642ac802905ba1c2c37c82e105b6056ca3294790c06024c3c4415b833e056c06c81170ab2066c12f81be833f036401482df05b6074468a8027033e09ec1a18a6b0ac20eca0e8c15b01b2045c2ac819b03ba06fc0cfc0d905c2009c54282e104f61584543415b81b2156408b82e1036e009c0958d1503ba2a142b0847d150d04ae16d82df068903661a880d90026372206cc01305ba1c2c08b819b01b22e8c1a8815102b20b8416d8d651a6638a40ee8dad14ee29d414082b31b161d9403240d9822e0b74170812b00a602dca2f80d9033a06ec6b28d33174a362a095c12b0052) (q (ReplayFast.packedGroup 6 0xe44450841b04e600b408c81a484e70e4410dc0751ab5073626984d122bd04660888b33080e115c222862502320ed2088cc13022207340a94157982604440a98157039b37a41c8827282af054c3558407166613040ab83a508ee1aac266821b1779055e20386ab099231542608b331826054c26884cd039a090c5c18157088a0ed2121c37f0722375a0e6c4070d56132462a8b3308ae11241da4111880e048c20a840b083204446f1920f18f104460a9812307261adc244805309a6133c266831918c202046538111096a20dc41e87e110da47bc68e81cd06ae375a0e6c625009e08bc11391f9177e06bc0cc832503ed0446088822f1b75020635b8393099e13343128103096a020498241a58a8231b20a9c003024606946fa815310ea3a0c20c920f1915054e00181a51bea048c43a8e83241e322c00c810d039a51b47384037806e134c267837d1b6a054a0e6ce771a4d069609185230006069470d81cd1ce211040f48e3b015a101c22b41e988820e8c31941cd8006069470d81230a46103c05683b71c750696001833f00263a3a04fc393247d01e66598cc3057632fa016c4cf099a11c45c34003a72a000c09181cd03d201e4607809f18c2090c016406980ea351a016cde906fa24d43fd87f70fe61d343c0873b107a1f8c034802d1bc6102c693402d855a00b2034c189030a34741798ca6805b229c0348dd1012a109c6f481a5050e100c145844500590ab629888cf194d0a2e2138095080611a49ab8624805b229c26984d10a6e0cbc0168ce9036606bc07f8314834b133c266862502062c5c25a4069884e4c3c22081a50a02141c27c850f06660ea416d8454800707a4091852300060de4056841500d209ce03a8d60848301d445b40698246148c0f48003015a101c120400383d2027c03c81230f322f8c0018415185a01a403c8799024607a404f8be3000610546168273080e00164f1860c800713340018c2d08622b8a001c4d3099e1344266837500061f543ed87330fc2204c41e835506a6349c258800509da309c355832f034a3052001c3750a46134c2678705062e2fa4001822f06aa30243fb86bb107a0ab2139c6010d9a16da0f4c09f272a073403c81231836375c63681e91c62090e2188241984a0c3a0f4c4cf099a23341c784150faa1f6c409883d1a4e12cc71581030c490696629930e813f4e540e680790246133c26681a5013e07a46eb841b067e38041208e31119a0e3c139424181460904182810b099e13345798ae3097601920f4c12300f207349ca8225013e069428b81e904861fec01e80071a39090e28b81e90f02090c2c488cf194e14c41a28d4684871e043ca851703d234746a389b7113e329c0ee8cd282a7133c266837d28e1027e0d28225181e306c04f877d0fee00f45fa858917f60d14447853117d1027e19f8c15099e1344266873b09ce309c04f85f90c022fec03a805d06ea30b42398153089a2baa04fc4cf0e76139c613883d0f561d44439841b067e30542db895d0d560ab46169253181208145ff809f0846110496341a5844a06940098c32834b069412180131c6909ce13987da834b106c20c8def1bd201a629485ff034a01a433d9489296e0c72121c2430a4602b2121c037048637ba139c10d1955090e2ff84d3099e0cac90286ab0aea20441ad866514ba1fda112c7990dca229c29181e9883602b20e6c079024607343cc81e9114e0bbc1d5827283d3161c1e088a3078e1aac1e688850d8e1b34369800f03d2103c14586e112ba11c412185cb06c507a62c3833f0d1a08943be88cf105214c479e81e8878f161c1e388850b72314c298882905160cfc34682250efa26da145c41b081e002414586e0844b1cec6938224878f133c26688cd071e10541e687df0fb61aec3c0883d103612cc0868009045e26dc41443c18b0e009c5b441cd8b0e48140e683c70a5e1acc1e043cd899e1334466838f082a3aca1e0cd670782351a1e3c58707dd0f0619f8d4c839b009c0e643458016134426685b50b72176c300871100ba1a6c17a8aea85f710946134249884a1b82112c2fd0dc102b61bc89350fe24e7a040c781108101e60138007099a16dc03c8e1324de0894005931d00fe228c1e889a715de32143964079800e009c2db939500f2351c0058249068a4cfc3b58c6127fe0b6203cc2fb00f202040918007004e16dc2668345015a2b8a1a2c4cf09a21334575880d15e502be2668ae2815b25742db84cd082a02bc3b580ad059638cc4d38d60815f106c207823318a231e4366800b015e0d1217dd3950dca229c09182fb082a103c20d88850dc20d862e4800885f7001c418803d0fee20f439d88730ff61e0409180270b6e1aac69386e1055a22142e48009004213ac43e8665105206940db88a30cde2162156c4cf099a0dd42584249899e13344024233882a106c63f422580fe22da0e6c007099a16dc005933f27fe269a091c2250d8a048c0e642259c42089466b81231c8206bc6b684d309a2342c3f38a531a75048e0918e9d1ada1b149ca8dfb00ea0de403f8c3e844b38840918e9d272a37ec26984d1044a3a540da8d0b005a150c19789590fd1089671081231d3a4e5419f8dfa839b0edc720416386ee3242091c163187e07346fd8391024507360b18c3f1ada01d41c988751d11058e03f86c4824701d46b640e58502) (ReplayFast.packedGroup 6 0xde19b824a805b18440ca83e28033470c8dd8cfd1f31002686b8f5921aa436c0848fcc8007009c2b9400180060c64000802d00060bec000802d00122f8c09184cf0032085c5f44019a41a000a004d20f0007006401e8037001200b400080031872004c6198123071a319c19f885e80130024000807f185900f605180190012048c01b8233004201fc09185230002000c61c8c2d071a05a491f40378012000403f8c0e80330064016c07f001100660008c0f00322f8c000800318720084091841b005a306c00484cf076e30540348c2709ce205410b87e317d207340d78bee805b058c3f894d2803300040018c39005a2fa401e8c27006e306c2bc837702c61f844348018806f10ac2388e55006d00f60118001000630e4091840f034900b6000802d184e000401e822f181100f6091840f1a4e204c4418001000630e428e9240805b0004215822f006e00b460d40378002302421584cf099a11c410981fd17ea0a5c5ff828116a100b60008003187213342bc837702c61f844348b7b0002048c2078c27003300040018c3902464a6460481270c49002600081230f32006400480370dc200b4453841b06c100de2078875114d002600c80010f32000c3b88123006e229c02986e11a4e205c40987f511060c6421a800924fa206c0218129106200f499786e480a7006401b88a708520c6201bc0190246000c3b8851d00021e6426780371052008c02986e100ba0c5c3ea87e102c61b94238842316f1017602986e106ee1b94238928d05fa1072029c023034900de00087990032048c0018771006e002402986e1030a09041bb86e5008a01dc03e8099002d014e2678d27102652fc44186e524fa011492e881a806f00043cc80190246004c2e488a3036e1b845d488588033048c001877100021e644428019005a229c1c68c67247e1b8441b883d0fc21f6c0b1870524761b944148009008a061449f402d8246483c0048319099e480c2998829042e092200cc1230816105420c86e1114e02bc00440018002048c0018771005a1b8402988850d6e0f344538019001210b402e94831051006620c80370dca1adc1c984cd096e20f443691ef1062013c2c9883f1116043400c851d244a02d4278885b2532335440d405d87260174004841900f304344a1888e80bb00b404086e080a7000409180030ee200b4370842300ba20a403c88a700a6002404a81110dca0ffc220868d067e004c4514079805a1b8415d81110dc90176000812300061dc401686e1084601740299483114d014e01686e10846014c26784cd0622106c112847117550176000812300061dc401686e1084614742698009012a08bc40d86b90a821b9415d81fd07fe229c42d8441072207241698830805b00b4453805d10ea221202ec39318cd00b600e80e48003048c0a9805d003a0e44450821b0002017409181530a3a0e4405684cd00f2027c0168c6d08562dea04fc01d0a3a0e4418b87db107a027c3ef87810faa1ccc0568e31260a03b203cc12302a6000402e801d0a3a0e4418b87df0f02223c3ed883d013e1f54399807901db07a40168e0f198607340d78cfe80f3007428e8391062e1f6c41e809f015a13340ab8e3080bb0174a368078815f10b418c407980ba04640008153024601e47158d27103a205c3c0883b013e38c4670920d18da223c659407980ba046400081530246133c26884cd0a56483403c80af06322ccc1af80ed17060e4c0908e651986085ca75412189a2133425c822881db0c6490680ed1a4e207440b87811076027c21784331986223c63f40ed9c16073467c8187036603fc2dd8314815f133c26884cd176214ac0574079a41a1fa43f287810e7620f4693809f00f239944478ce118f102be377920d099e13345c38bab167e0e4c2298bb9141603b405787e90fca1e0439d93051a4e32fa076c42f1c1d02be132813b028e07344ce405d8232000409181530a3a133c2668dd700ba06846f183070c22349c40a873b0fc62ccc1d18dd1039a33a40578c89132634742bd84f30a7606c46f740af8232375c09181530342378c59983a3074a0e9c0008d27102e20ec04f8de900ba000c23c80ed06be02bc25c8120815f378c69388171076027c6f484d1099a02bc0a68b8304532ed42cf8027176505366f18d271026220c40e87550c220614139814d15ba10c42968c611bde334460f8dbb0452366a139c185048716ec09741a18002054c1218de9072613340d08b7a848704646eb800100d3133c266847108462eaa02ec123194e054c00081191bae01a41218de3072637a4238805c8487006c0d2c1951a4d0466000812302a60dfc08c80688343133c26884cd17060fa45c3415788462dea08cc37f09a60d5c3fb883d247e1cec69384cd023239940888baf198504662178b7a8223134c1ab94c90ff503961c888a08003101c09181530a3a000c2698c1302ae044459981190002378c2098c6101ca069459984cf099a0e945c98b87024347fc01440e582a6048c28e8b330002000c12183b7074e0e9422b9245184a00a4228812701a2003c072804f070903960938dbb0dde133468e8aff099e133439284bd27520a140728b508003133c2668273048611c40fe8213074e13042618001264634740d08b5102420a046dd427389a600b40d2c5411bad04660ab81110246054c28e84d3003a)))) (q (q (ReplayFast.packedGroup 6 0x6ae0138a8d138a209c55f41a180e613020cac2550b6d060e00b8077012d05ee1449352822b212407ac75926b5036e0898003845a000a065c72511a1022ea6b8a8680d3004c1d883c8808b01fc18c800910ea109490184f709fa01140168adf0ff2483c9ca920d19260b9c20380690116032c8e491a32366474480c91d31f3a184429d87d88197009c2038079093601d2045c97500f2017c2be85e123b2047c8e64079a1ba43947e7811f1eb501a687080db00e900b693a807f01fe00b2022d20309fa4834907807d00ee018400b8097046e480c27e807d00ee01840ec827b08b900b624184810dfa01141e88366803310bc61a800509810026004920309ea199c27e850300fa01dc07a82e0801321d49ca920f058a00249068019005a3cb48f290231f521064447877f0ea61d2c33a838906fa473429591bc805b140c18c84390ff210cc20380190012483490184fd034a01a40168ec3046a3d1a034cf3b046a0162016c11f0c223ecc75789b70eee204c1ef846106d900661628009241a40a48f591dd0632184420384331f5e022c2818439169e0f8a004d20d0642165c03c92030632483c43a87f9058a140c27a84f709fa101c19b84390892009c0c181a1034a032c2958c93001201d415385e1093600b41bf817b00323e6400f81948013032c295859700f221d4281920309ee13f427a833708920684004876f2879002690184fd0a06112406582c510ea14ac649920f0b2e01e427b84f5066e06840d2920d00ca26840348277124212645e6800880d30c64281807908a601a2065d20f10ea0c6490184fd0b2e01e4162850309ee13d419b84490342060c21c8407241a032c03a81b0819721dc0d5901923a63c8408a8611032a032a0d5c393035506c62cb90df1dbe0e4c1e241a180de01fc13180f515e203fc4048cb514ad060e90184fd06320b1443a920f00f2165c0d0807f030506860d281a100ca01d48738aa51eb906ae75d8f27023e3a9a0d0c1a106f60e4c78a852b1e3d068679491c906fe14ac8dd417ba03214ac80740cb80320f8c295808b1f3901e60d0807906321fe42178433080e48342818439240613f4065838b070e00b675f8eab1e6a022c00f802c819706941dd8065010201d4013817b0196379c15889a1035643b496c83ac835701d452285df171e12a44a941a582ee253a0d0c3190ff2069490184f509fa13dc2178433241a06ac0d083710af2002c7e990ed1ebe007c12d41ab85ce199c0d0826315e2002c86b41a580f20c643fc8433080e48341c38075034a3f547b0811f21e906961c3920309fa13dc27a8319085e165c2ef81a5004e2e5c65a81a18cce0eec0d041a58bbe0e1c90184f50cce13f43fc85970d564b4419b92af01fe098a0d0c33704c62bc4404407986320eec2cb80790307480c27a866709fa13dc217842506720cdc03b826301ea03fc5788809196a002c24c90e680f30c64217842500f23ca41c380751dc101e69068319084a0e2c03a8fd1071601d418c8425085e439c00d8321241a0c642038425086610bc3fc80790bbe0e2c03a86a921d501e681082a71e563e9c8ed807923c505a600285b682cb149428e902882c74764793807514260e4c43a91d282af05947bc81691ee2055c03f8ea282af055c0b18f6c82af055c0b28f7882af055c0c18ea282af0e440ab418382d201fc7b8416982d23db40d0852f030506860b48f6d1ef2055c1c388751ee9060e0b492031ed905a61a180131eed059600993951eda3ddc0b283431ee105960138f5300ea4e547b685b700fe3a8c1bc838f1ede3dd42c385b50a62433a0b1c8751eea0e4c0abc0751ea5054e07288348297009c0a58177137253f44f5414da0c601d20a3d0f70cde43ca0a2c9cf0a6a273209dd3fd05820f9a096c937022504a6003933e824f1bd438182b916d1048e57d937d157d043e099810e81cf080407388a4823f007c08f41219d523af4797888f0efa21cc79686b7244a13c40d5411f911e1dfc3a9877710261514273849d246d039e447877d10e61dfc3a987771026149404586110a8a0f8c91b80e70549046e0a289768233425485e90350f4e42da088c299157d04261b4914081db060c0df400180024f52072c0010e8102be05790e3150643ba057c0af21760e1c85f40af87060dba038ca5f069501ae3928164800b001403f806a800b01c40578127097e004c07286cd0009039692280b584f627d2057c177059a32b2056c09f123e1db4481409f90721e4a038c177059a1692035c177013e4934042801300de01ac05680af025a50bc9c384bd0da21b2c1b282dd20c601c2057c0ad02ee027c042806b00da01bc21080af14be4c8c05a84bd097e049c1b2828d01ca01d40059063184a0aca072c3eb0d862a8a05ac177013e02d404240ad82ee027c04280ad016b0b348fc40ad897e0c6204fc07702ee027c03080ad03b2245c0f182cd12ca12fc22b40ad8a16003c93f812924322464484891f2852243204fc0af059601bc00980ad013e047c6d480c104be240c45e8329123d02be0bb802701020b9c23a809f815a046c094806f00c205dc00b81d9013228f490e809e815b01bc0308177001e078c48b81d912ca28f425e809fa4ea107427f83388103021403782e680d301d4376405d835e3f3a029c265018e0712021c75902b100f679185e11e49) (q (ReplayFast.packedGroup 6 0x27040138a9b0e4201b4371801315320f3c80688470ec601c40518b590182470432b82a3153e01e40328177122e04ba03cc4a901ad01c600582ff004e2a6c54c83cf00261e340d7805d153a4f9c546806905ca097c99f81c1025208dc1018071010605dc57b80651ffa0a3c54540718406002c17f89c1004e2a6c02e8a9d27ce2a343908a99079e403442287bb002601a4172933f038201b404b82a112720bc40e5865715160a8c1488a9e80d3002c17f80271536017454e93e7151a1c844e0933f0f1a04a40d780130366459c7f38a9901064de49d38ff50182028c15882f70766244c118405d96a6002c17f802715361c644e0933f00da1e3409486e3151a34840b881af002606cc02e8fe70bc201fc041922d1fd63bdc54a93050efe1d2c727913d257a013c48d824280bb009c54d8013036615848a9402d839e02d2012ce750b3e152200fc045004a21d49018513241a4e5418c920f080e0544099838100ca109403a810f0bc2255c00f802d1dfe048408f8f04805b34443bd87a1003e17841c9917901ce45ca012c875004a1fe49ca917b22ea01fc780839300ea42ca012c045241a21d418c939508661094034815122de45ac77e91711fe245a435b8106804704cc1868064804302dc447400f80463d6c01081bd21c206dc7e7801f004a003c01290bb00463d6c20d90e4804b304ca36802100463d6c0db8fcf21ca223c3be88730eee204c0de90e10a36437403c812b085e437a010c0210ff2008487280251f9e14940118f5b21424384a6e866f0efa21cc152946d21b900969068021a1ca42ec0118f5b00264384010841b001d008e00990e121ca0174213843321ba42ec01190a1005a19bc0d7903911c20092011c05d086642ec203801321c206dc7e78023001d0176872807101b6483c85d8089122e017420a90df04560494210813080bb01747e78013241e42ec011800f21c1022602e8fcf0026439490790bb0046438431290dd081e003a038c05d002600b418c90ba80bb004c87290e1035e06dca419039214242ec5b6866f044e426411f8e7d0b024372016cfcf062206fc0168b6d09f64374678840f21c900b6188807100ba00b40028125004e16dc057402d80ba0c440388da90c4a022404883c3005a161c057409188620c2202ec31100e206fc17c805d16d902261888071037e1554a28866700ba01bc05782f90862047419e407181223d6a02ed353088e15543339451030e01bc003833500e200cc10f8139136900961139098801f15640128f5b16da439400790a1012219bc0c2818d00ba40e40938111022642bc23d8089012a03641ed8143050626641078211142215c44a640d9931e224204ac0d9131e238a044c91702ee50bc0308182804b43940138559217600948508da90cde2db40448fcf00ba08bc11390392132097411f8e7d21ba025449f862517ae04e40798130811342842ac818d106606fc3be84fb10e60afc86e4025836e08ac1108fcf215e426441986130efa21cc24592210d560092007c1b32176106c0108523207214f4007812d011206dc7e7408990661df4439944b011104b685d841b0042148c85781b71f9e20cc3be877910e61cdc27585630d561ae42ed80258b6e438a007c127207242ec20d80210a4619940db8fcf148220cc01287770efe1df400790af0f4a1d4c4398205213204b40858edf00fa060c0068bd7049904b67ef899521b9009685d802310661dfc3a980251086022610e9098804b040c01289b5265e0f0a012d0bb083619ac01188330efa21cc3bb87a509de097c0be85230602354c244821d21320224309848b27da082467a8853048a03ac0b5859b02a61da434580250675049e2ac812704da0242093d0bb067e431c0db91f11a02033c56d8420822742ec1968223213102460488fcf21762f9c3be887321ca438485090bb1f9e149c33782a516ae279c86e409181222d5a088d099047e02240888fcf003e21bc8724111837643842ac825f033606fc84c90e5065a483485d403784f609b42cb825f000e00dc15881b31fee09dc08981270ac204440e84037800e09b413d81b31fee09dc003859704be044c0938169006d044e4ea8afd02262b02093c127025a274455e85fb153104b60d583cf0a920b52093cafb13a61a1454d403780ca2bbc0e881ab2a1a044c2b08b0314d62a6c0dc80370fad044e5808a9d150e0f3c23240db8456003a01bcb3713d5000e36386cd01b652c40138003000a1b4c9df80070d56522401881270b6a161c089812d1122199430684070862057c0e281b1075e0b9c01b8553141a13ac50881af111a0a1451c8b6d0f461e6ca5e8372838b000c36993bf0062049c09682b31122009c2da8587190a3da2096c03105661b1c36680db004e06545c541278a62044e36386cd01b61b4c47b860c81b7009c29494b701b5000e36686c70226049c2948002824f049c36686c729620e7c1688337025a049c08986d3036214c447b845e83632574a4486d3001e52dc2da82b30b0e30ec3df412d824e044c369800f0d9a1b1c2d785ad178a29342e582f508aa10bc16f839e824f009c01882b30226117c22e8b2f0972111c7b484c505ed044e08986d3001e1b341418c9704aa47f44998c25097210bc642839f1ed2020c02441138da6003c36381130bee04b2089c1270225035e09e80d71931) (ReplayFast.packedGroup 6 0x12a40b580390156212442387590ec60d3c5568065015605ac0548ff91535014e0328053010a4eec55f408595f602142298ae4810b000425192f504be098455695271535014e57d8b010002014c54d808510a21f449358abf04d6248204ac0010f9621249358629157e02d457a405380a62124042c079203900060008afa8103019458184ad157e05b455682cf069e074c99c4001810a01946ea8abf021e203c0678b01010a0194000806104dd000604280651baa002c04a80cf160219649e88177000a2c0c08e80bd07362ab43488a85157e047c0ba808101ee2bd4077942b108a1eec00081df26c1033e04280651baa044455f4085810a025612f810f2949021602e8a8513a605bc04a82e3010a11ec490820116061e742b284a90f4a212442288470f661eec3b182bd155a4e141a7856b26720774052941d18ad0256388800b00ba2afc0888b01021e274c04380df160619643918a8502de040c2b288450f7620b4090923d04b20254576815d019e03c456c83b9069225349a88af500e6300449482cf03c90486101820b26722ab208fc2e5021d047608e8665010a2afc08782e515ca550408e811f00161c444e9826115364bdc32c8849108a211c9e88759104a1e5c3dd882d0ec6037c58181210c5618c40928aad25ea01940938203285a04f40958413164d04ae388820d02ee54ec57a812d01a604aa096caed080210ec1908b8c825707bc00b4127a47a115a092ca850cb209fc405952704160304576825703360494093843d0dd619340958af50d4e3004ab581c100ca07ac09f83be825711ac233813f030207aa093c3d707b2050457a41258dd21a3c21e8af507ae0502090c7110016047455f810f04c22a6c06f8b0315ca550408f865927a24bdc424881f05ca4ee409086890d220f5c556841f2ad60b62090d2f7108e22249dc86bf0d222bd4556820b0281047e12f827d00862afa08ecae52a82047412f8043294904765808111157e2b944e9817308f624841588b030d6222b454d869101522ab2089cc5d15350446171810f04ce035a087c043021e0c9c032410f800a52a4581404385c61c446bf92f71fc2212415881070eb2043c0218a9b2a4e2e0457681a701ae052c29c80a3123653f409d89b88087274c97b80431091043e13689d302b22a6a083c2e313d62ab400282b5160504060028b0281f74f843db84e081e72afc4f589b905ca2afc079815513a629bc1308b0110162a6a079d4fd0429039e0bc8abe81c7219456840db85ee111422b40d989fe2502040c3bb0101035e02e8b70819b0f6c54440cb82ba2ac2047c08f10a9021e02e8086808f061c02340bba19240dc86888e1212d02de4118ed4816b1a6c25c82c8815f01f40c58182812b2f6c6fc4089863e01d2042c02727ce2c02008cb0115820044663406d804e00444d3406b8e4a47f49a9405d8022001402e800b0f1a066c99f82ff0252009c3718013036624844d8808500da0a8c22980cb00d6321403a8bc313ca2ccc43a872680db224403680c701c61d5c3d8941d160241dc57e408588be01c661282a280db27544e981d113a227143239167200900465a9800b0f1a06cc0d7801100da0bfca3e805d033604a40ed807128fa009c577871b07923efa038c013004e454c7f5852103221dec3d081ff288e219403a406d8022002c3c682ff0252009c00981b303a22d4c448915303da01d2008c00b0f1a06a499f806d05fe009c0ed807113ae274c38989d100220214027809508a60f3c0bb83390e85021600893e700161e3499f806d05fe1b8c04281d70a0e09ec05d81af002e08dc4748c29012d021602e80710022114c4e6864f019a4f9c4e289d102ea009c4e9800b0f1a06a40cd933f00da1b8c0d781b306720f3c9c0843f10920c8c3d989c9049e0f444f283b90406020c1f0809116a900469f38071138a27440ba802713a6275c02e800b0f1a066c99f81290dc6076c00884a100ea07b42748847111223644e181cb010a004c18c891b0b760bdc339408593ae271403a81ed13a2128401389d302ea13a4423888911b2270c42487b3104a27340a280cd0c9e15fc08086a7049e0f5c101847f05560b042644079804e0f22038d3e700ba002c3c682ff0252009c0ed81af03660214038807d0792004c06380790afa3f9c01e82610036063c0fd4071810a002c3c681b3002606bc038805d018e4f9c99f806d05fe04a401386e31336056c1738079015e3f9a042c00b0f1a06cc0d7807100ba066c03682ff0dc6020c1dd93e7004e021404440af810a241a04ac453055102269f38453157a05c4483819f15d50216063878f16b2028c11d823708a631f404b82f080f3009c57d8abf042a0ca2038c05d018e4f9c005933f00da0bfc01386e300e2028c13d808902ee0d6468680fb0396004c04283bb23fa1c3c5ac8afb16b2241c55e8aff15560ad403c408980da01c413d81db0022017406393e700160bfc09486e300ca1d6c04880890026020c7f38907079e192a048c08f002d02260138afb157e2c0c10a950c80e3076c008805d018e4f9c005878d035201b417f81290dc601d4189801303660c64038806502ee245c09780890cce01a2044c17700fe2ccc9fe86670e1101e683b930b157901c60558157042a241c2ae864a80d30e7c307821480bb002c17f805d153a4f9c546806905ca))) (q (ReplayFast.packedGroup 6 0x271a015c56101c500260c4807b01060024176804f19121d242c98af1002e024411c80d108ba00ac23b819d026e294a015c07b0312005c041823901a202641a084830de20232004cb33005a001c0c4807f00f6020c018804702aa245c48d80ff009600ac2638091001203e404e8437158d011e0098027008e3da402d8027008e3da417b801301a646945998027008e3da42e986df035a02040c480310dfa22e41cb802d000e01fc009845f00160c0c0498499219643bc81d90d721e243b477190e70a76110c0bf857906ae18449cc4093831201fc04180bd129d020601380471ed21bd4a7086fd05ee0304018802d000e01fc1dd88750172312c07482b10102114c069800b014e064c4e3877326e24de45ad40818026016e8d2845c808f0bdc0188b33005a01fc03d8083002600243338a2f089213fc2aa80810662011c218805b0552075202dc2751bf2266405c952d0b49011e21b829d04ea024c6fc4031831201ec0418013004e026400b804b0766025422282f108ba09d414189991ed22dcc9b9844f0cb900b60238031000a001c0418027005212e42188c891ed200b404d878d00b606cc0d782e9047500b6003818912360b0c17b802d145d026e557828c808f001c04186dd05864af4023828d01962cca023c0310f1a004c00392e1054600c404180271ed211740048a61008d025621180da811b01ec00986fb0dfa07dc0d980b080370e445e84015817e13240a7400d91da1cfc2c381e7004e001c041807b002636a4578809507464c7400a8eed0b6a13d427c8531225a06fc5a289a9035a094c00d800d06be08f491e90f9080a21bc0469124812b2ccc0f34015812a0e3c00a409584a244ca040c1a927c500de013803680e311740048cca80d30f3c24885ee8087010c9f38b6d01020e7c03a80270016017401c80d707a20f2c04a80870742114c0388b190b6e0c4c034409596da01d4013803907960174005804327ce02046d4819501be31ec042c59f14cd010e5b680811b520e7c03a8027012a017401c83bd0136035c448808b008602140fc807d049a2b0455a80d301aa2ae204dcb6d012a01d401383bd010236a44908bcb008616dc3cd8c7b1276019c10c409580160f42040c27b0101021601380d7011600040fc8c0515822ad453d8ab88087117422f839f16da493421080431b52001c0058095010a280c2288a4b07d20a4a04ac42108ba06bc8f8889129c2045c35740858de61bec3818663025203b2021c421073e022464390110de6010a040c05d004e00dc00583d104ee06dc13880010c1e2f9c3bf87dd00ea0ef41898c7b010222ac0338219000a4cbc01e40818002299c008860f0ac233c42cf83bd23a901e60b1800e80cf1784000405980b240bc0d790f700161e3403c81b700ce009c01c91df23b201ec041807f134e47b487b8027007215848ef80d722aa05cc029808114ee0b94043917d044637e2040d0f722aa009c01c91df23da158406b817300a63cec2f39061030a077484880810562023c49483b301822d64051810b0bfa0192040d0f720c2077484881e101ae40344238889108a05cc79d80271d3245f40cb80c116b20394051810500ca00144a7809b14cd014e560808b05ca014a03cd0f70016016481781b700ce47b42d080390ac204d2037c91b03460bc2033c059037640ba02cc01300f201140338f3b00f221d48f5920f00b20c64086806e80f3020479d91a1002647b403c807b010626dc3bf874b067e46c404285c3074613fc282836b05d5021679d91c7116a22fa03cc01323da01e48d04081a342004c8f6807f00f30d0c8ec406f880e10947ef91e480cf148440040538b820582021ceb9112101064628003038d00e6567804100a612ac0818afb008600e44e980ab02d609e47088921057a2c0c55688d525120d3a01ccacf0082014c25589d3015605ac01c8aed01920004580899f157e2bec38d84e12606211c12f82650ec62a6c0548aad069e2484581405395f601040818acf094e010c029825f13a605ac01c8aed0792137c4248845104a1eec0338b010e3602041328a63286a53cc1908ad9124202a49b2806f16062ab437a83b90d224ce4075834908da081a033cacf00822bec253810300862f64029c9d3008205ac01c8aed15f6014c58181150ac9014e5728afb008200e457689d302d6014c58080f50129014e57d804102062b3c25393bb0085010603280411602014c9fc8abe80a7019456780051606014c2528afa80a70194029800516061c440208b0113a6098454d8067155a0ad400092d915f5019e160820b2ad647d4033405380022bec03c876c8083019457d810113a605cc01c8aed159e0324000845b094a21443e8926b157e0b1c0298a9b04ca03ec0e9804080a7274c567845b000221443e8926b01cd010e55f803915da000496c80f3008500e64e9803900a6375455f408195362c049398afa80a72bec0298b0100020f2414a405380722bec9fc8abf00020f243b6812303863514083403980ca014c5818039157e020454d826115f612a40214081810a2c0422980851602014c5818065000200e455f930d0f921eec3e7876715ca3514040408580a62c0c032800100722afc98687cf109a091c57d403984ee014c5818afb00ca00e457284531602091c42287bb10921d640898121247900e603280531606) (q (ReplayFast.packedGroup 6 0x27c06b8027007200040098077005a001403a86f700c200cc00483cb015e167c88a91d50ac2004413d80451fce010c0438bed151a08fc82c402d8026002c0008063007e01f4170815500ee011417580428057375413b80131b52538437887d31242009c00083c900ea16dc3cd8693127602e4022811a804b013404585c11162546c029401f810e2a3200cc2a510c60f9200bd20f0019005698289b723a90036007801900ca005c006918f006e448c8c68015004e00e402e801f05ae1584029401f804e005c006951f231d005600b800f001a463c00a800b2546010c00dc03700d616da00cc027000a005c00685b7231d005e0da80158026412c007800b231a00348c78037224606fc0cc801520fe07cc0ee8027007226fc0218561150e4f9c6428a77192e021c2d9826f23e2036200ac00d000e463a006c597001e463430280668013009c02e8a6680030054013800d27ce01ec004801304f60a0c0fa8019164a005c0cc80d7000236a41dd89a716661c7c00d8a67005a325c5ce872b0c7e321432b8f6923820d749bc808714ee2a843288aba80370054013800d27ce01ec004801304f60a0c0fa8019164a005c03a800113321aac2cf8c0d056e2844a9c4019802e06bc00a8075001a4f9c06b8027000201ec004801304f60a0c0fa89991b5201fc04183bb000a245c9b78a6705ee1c4c06089a7094a13749bc8b59108e028c44485a50562088c5b08df9010e2a8200bc01500ea00349f380d700f60024009827b050607d44cc8da901060eec01381bf0a961c94533806d166639d40b988490eb2005c48b936f076a03040bd80dd1ed2028c11b809704a6340a00bc3bb002a01d400693e7002601ec004827b050607d40df854b0e4a01b40138a671cea211c44487fd108a20b42db80010b3e01642528b330e1e19940418b250d82005c00c88f9099223dc263829f046e114c16786bd05350066814816523ba479c846861104d2156c0c08394802f00349f3807b0012004c13d828303ea009c00a854b0e4a299c0008da901060f5c04c84fb25fa005c0398a80802b004c006827b05060054392808300f6325c32b8027190a3da432a86531b522e744cc800903ea03b40cc851116660d740598049241a0104158802d06a2152c00293e70cca01fc1dd803919ce0194866890702324df463980bb15760e4419f8068802b0034009827b133236a49f3800900f6020c1dd8015056231f417b8019059e0abc0378453088a2be4264831902cd0066009800d04f636a49f3801518fa0ac401385b70cca01fc04183bb02060b0400c80bd029221d404a88870c3a00e4673801b00b243a47b18b230549006e3a2859f26fa2b0a00cc08300fe0034009827b1b524f9c00a8c7d05ee2ccc03d80090632009c2db845703b21884222835f09821c340b38ac6802b004c006827b050636a4004807f00f6020c0478017002a245c0748cad00a22ccc1db81a0802b004c006827b1b52020c03d808f002e00bc03f8009004e16dc4cc8a1127ce050c00a90b51dae007c203801b2151003603f8027003200ac03a805d0002009402393950b6e4ffc00180d7006200342b08034808f00640158075004a009c000805d001201fc041801300b2011c4908bcb169604d4532806501fa158422e843900ea3cdc84791e700aa077443a93af248a417c8ce91e11f6606bc20888192055011e01280270002017400980d7006215848a98035811617049bd89a68063009c0188010804b01740048013004e097c01b8277036609b406b8025000a019416b8035006300c4560403580022b542b0908f20be50542f14025804e000402e83bb0022299c2b0802500d900ae00c800900fe01ec1dd8013004e00ac2db906b21e63b9c01a8047036e09dc0d98fd703e200e402b81030ac20332023c027005616dc00c80090776004c85381470072275409a947d15824f3c0b88a8711622bf2016c0090c3600b2015c0190026009c01c802b008e43cc2b08031800a01940138039001238cc9ff83bb125a2a1c018804a808f0064015800500ca009c01c80091c664ffc03f83bb002600dc9ca80030c6a00c40238a8700974b7c4544047816e158405090c121da0e3c4e3402b804e00e49ff807f00262b04559856121e63b9401b93950006248a00cc02b27fe002400c800500ca0b5c013803904be38cc1dd80ad0062011c02585150731012e1a687cd17750066599802b002636a40188047000a002471993ff00fe0eec0138bc700960db402783a30032009c01c851503f2269c04593368033165c00c90cd0e1a321c373401988be006403888912145013e2cb821900ce029c00c943c809701fc0098da9001201ec07f82f711fa004c6d48bd2808f00ac9ff800500ca0b5c0138039001238cc2cb807f0776004c5608a7715662a8456a85610b8208641a48abd094e13944ed8849108a1fb4416882b068e4d7c58c8311157612e452c4031801200b648d8b4680570eec01380e3005a00c4188803900560d1c3f7884b203a2ef2018c00900f6009c0188277036607c401c8047010a01d2023c027007200ac03f8013008e3b92018c02701c601fc0098031016e011e01380e30012004c01c802b20d243d486080350722006c3178ad2806300b401380e30b2e01fc00980750002019c2cf8a5904322e5459983a304ca321c54f402d83da) (ReplayFast.packedGroup 4 0x9c00180010792003a001c05d0002001492684210026000c13b87d3278653844bf87c70de60c2c5019451037e08bc1118b488007009c01c8001000a004c0088003006e06dc0d9803d0afa09ec00a87850eee15843c591d520ae1a545c8894d210d000e0028011013e035c01380390002004c4d3871f02e6005c02183210aee019c0048019000606940328007004a0422003c019000a0044000800b0026009c00b80430012000c011809f034a00344d380d7190a001c16c831b08a6373c19c4003804e000c2db4007800e0c0401380390e3e00047538b591e9e007406180c50e8e0e3c1878f9c803300240138039134e1c7c00080050022035c0b98013002e010c190857700ce103427288490eb210840518b5901c2031c029801b1a02007a004c0270072269c38f8001000a004406b81730026005c02183210aee157c2ee8067081a139442287ff001649342108fe7011205340298349190a0e7401d83b5001210c4014400980ca035c0b98027007200040098fe700a600f402f82d916de02940858c970846476400491cd2626006200bc0050022009c01c89a70e3e035c0b984e510921fb400080130622483400b8347272a1584033855f00be15f403c802128da4732008c02700720f3c4d340058056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37891 : (runProg 6 (evenMask 217) (s37891,get4 s37891 0) p37891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h72 h84 h86 h88 h90 h100 h102 h108 h112 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37891 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,Z7253,(R u1 Z3 1)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u22 22),(R Z5033 u76 76),(R (R (R Z1208 u8 8) u20 20) u22 22),(R (R (R Z1208 u8 8) u20 20) u22 22)⟩,⟨Z2133,Z6052,Z2133,Z2133⟩,⟨Z2899,Z6571,Z2899,Z2899⟩⟩,⟨⟨(R u72 Z394 72),Z3832,Z7451,(R u72 Z394 72)⟩,⟨Z1452,(R (R Z5322 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,⟨(R u108 Z3114 108),Z6694,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4269 u22 22) u86 86),Z7590,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5415 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6989,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4648,Z7741,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1935,(R Z5802 u102 102),Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z6422,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,Z7120,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7280,(R u1 Z44 1)⟩,⟨(R u90 Z1317 90),(R (R Z5081 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2162 u44 44),Z6075,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2955 113),(R Z6599 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z3868,(R Z7505 u88 88),Z455⟩,⟨Z1490,(R (R Z5352 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2360,Z6187,Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,(R (R (R Z4299 u22 22) u86 86) u112 112),Z7644,Z713⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6314,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z7018,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z939 u20 20),(R Z4710 u112 112),(R Z7768 u122 122),(R Z939 u20 20)⟩,⟨Z2002,(R Z5828 u112 112),Z2002,Z2002⟩,⟨Z2770,Z6460,Z2770,Z2770⟩,⟨Z3547,Z7156,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3749,Z7333,(R u65 Z225 65)⟩,⟨Z1345,(R Z5134 u112 112),Z1345,Z1345⟩,⟨(R u108 Z2217 108),(R Z6100 u122 122),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3019 63),(R Z6627 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7528 u88 88),Z512⟩,⟨(R u90 Z1532 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6218,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3201,Z6914,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R Z4356 u112 112),Z7669,(R u15 Z734 15)⟩,⟨(R u36 Z1824 36),(R Z5647 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2609 49),(R Z6354 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨Z1023,(R (R (R Z4939 u22 22) u76 76) u86 86),Z7813,Z1023⟩,⟨Z2033,(R Z5870 u112 112),Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z6507,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z7190,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3794,(R Z7397 u122 122),(R u72 Z275 72)⟩,⟨Z1400,Z5178,Z1400,Z1400⟩,⟨Z2295,Z6131,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6652 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4128 u22 22) u86 86),(R Z7549 u88 88),(R (R Z589 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5398 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2477 u44 44),Z6246,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),(R Z6953 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4508,Z7698,(R u79 Z753 79)⟩,⟨Z1913,Z5729,Z1913,Z1913⟩,⟨(R u36 Z2664 36),(R Z6387 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3451,(R Z7092 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z1135,(R Z4988 u76 76),Z7840,Z1135⟩,⟨Z2105,Z6030,Z2105,Z2105⟩,⟨Z2872,Z6546,Z2872,Z2872⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7258,(R u1 Z12 1)⟩,⟨(R Z1260 u26 26),(R Z5041 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2141,Z6059,Z2141,Z2141⟩,⟨(R Z2910 u88 88),Z6578,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7472,(R u1 Z414 1)⟩,⟨Z1456,(R (R Z5326 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3124,(R Z6699 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z678,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7595,Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6290 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6994,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4676,(R Z7747 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,(R Z5808 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2733 113),Z6436,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7126,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,Z7288,(R u1 Z102 1)⟩,⟨(R u90 Z1325 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2167,Z6080,Z2167,Z2167⟩,⟨Z2966,Z6606,Z2966,Z2966⟩⟩,⟨⟨Z470,Z3879,(R Z7512 u88 88),Z470⟩,⟨Z1495,(R (R Z5357 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2364,Z6196,Z2364,Z2364⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨Z717,(R (R Z4303 u22 22) u86 86),Z7649,Z717⟩,⟨(R u36 Z1774 36),Z5605,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2568 113),Z6323,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),Z7023,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u84 Z950 84),(R Z4720 u112 112),(R Z7781 u122 122),(R u84 Z950 84)⟩,⟨Z2009,(R Z5839 u112 112),Z2009,Z2009⟩,⟨(R Z2778 u22 22),Z6470,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3557,Z7161,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3760,Z7354,(R u65 Z233 65)⟩,⟨Z1362,(R Z5157 u102 102),Z1362,Z1362⟩,⟨(R u108 Z2224 108),Z6108,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3030 63),Z6632,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4080 u76 76),(R Z7533 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1539 90),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6222,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3212,Z6922,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z741 15),Z4428,Z7674,(R u15 Z741 15)⟩,⟨Z1871,(R Z5679 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R Z6364 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R Z7052 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),Z7819,(R Z1048 u22 22)⟩,⟨(R u36 Z2041 36),Z5891,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2837 127),Z6522,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,(R Z7203 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3810,(R Z7408 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5186,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2317,Z6136,Z2317,Z2317⟩,⟨Z3075,Z6662,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R Z7555 u88 88),(R u15 Z619 15)⟩,⟨Z1621,(R (R Z5402 u22 22) u86 86),Z1621,Z1621⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R (R Z6958 u88 88) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,(R Z4592 u102 102),Z7712,Z758⟩,⟨(R Z1922 u102 102),(R Z5748 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u84 Z2682 84),(R Z6394 u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨Z1151,(R (R Z5008 u76 76) u112 112),(R Z7850 u122 122),Z1151⟩,⟨Z2110,Z6035,Z2110,Z2110⟩,⟨Z2878,Z6555,Z2878,Z2878⟩,⟨Z3651,Z7231,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3694,Z7269,(R u65 Z30 65)⟩,⟨(R u90 Z1267 90),(R (R Z5052 u76 76) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2145,Z6064,Z2145,Z2145⟩,⟨(R u49 Z2920 49),Z6588,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3857,(R Z7488 u122 122),(R u65 Z437 65)⟩,⟨Z1469,(R (R Z5344 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2352,(R Z6167 u122 122),Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6704,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4286 u22 22) u86 86),Z7612,Z691⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R Z6296 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R Z7000 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4688,(R Z7753 u122 122),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1943,(R (R Z5812 u102 102) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R Z6446 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3522,Z7133,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3737,Z7296,(R u1 Z195 1)⟩,⟨(R u90 Z1335 90),Z5101,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2175 108),Z6090,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2982,Z6615,Z2982,Z2982⟩⟩,⟨⟨Z481,Z3885,(R Z7518 u88 88),Z481⟩,⟨Z1500,(R (R Z5362 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2369,Z6202,Z2369,Z2369⟩,⟨Z3187,(R Z6900 u122 122),Z3187,Z3187⟩⟩,⟨⟨Z721,(R (R Z4310 u22 22) u86 86),Z7654,Z721⟩,⟨Z1808,(R Z5622 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2574 113),Z6336,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1000 84),(R Z4910 u76 76),(R Z7796 u122 122),(R u84 Z1000 84)⟩,⟨Z2024,(R Z5853 u112 112),Z2024,Z2024⟩,⟨(R Z2800 u102 102),Z6486,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,(R Z7169 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z244,Z3764,Z7370,Z244⟩,⟨Z1369,(R (R Z5161 u102 102) u112 112),Z1369,Z1369⟩,⟨Z2241,(R Z6115 u88 88),Z2241,Z2241⟩,⟨Z3042,Z6642,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),(R (R Z7538 u88 88) u122 122),(R u79 Z551 79)⟩,⟨Z1553,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6226,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z6936,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z745 79),Z4448,(R Z7684 u122 122),(R u79 Z745 79)⟩,⟨Z1880,(R Z5698 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2634 113),(R Z6370 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7081 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R Z1070 u86 86),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z7828,(R Z1070 u86 86)⟩,⟨(R Z2054 u8 8),Z5915,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z7209 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z3817,Z7419,(R u79 Z340 79)⟩,⟨(R u84 Z1425 84),Z5191,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2326,Z6142,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z6667,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R (R Z7563 u88 88) u122 122),(R u79 Z645 79)⟩,⟨Z1630,(R (R Z5407 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u49 Z2518 49),Z6262,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6974,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4610 u102 102),(R Z7717 u122 122),(R u15 Z764 15)⟩,⟨Z1927,(R Z5791 u102 102),Z1927,Z1927⟩,⟨(R u84 Z2691 84),Z6406,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3464,Z7111,Z3464,Z3464⟩⟩,⟨⟨(R Z1176 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z6040,Z2116,Z2116⟩,⟨Z2883,Z6560,Z2883,Z2883⟩,⟨Z3661,Z7241,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3703,Z7274,(R u1 Z40 1)⟩,⟨Z1280,(R (R Z5076 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2155,Z6070,Z2155,Z2155⟩,⟨(R u49 Z2930 49),Z6594,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R Z7494 u88 88),(R u65 Z447 65)⟩,⟨Z1478,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1478,Z1478⟩,⟨Z2356,Z6176,Z2356,Z2356⟩,⟨(R u127 Z3152 127),(R Z6709 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R Z4294 u22 22) u86 86),Z7627,Z704⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R Z5477 u102 102) u112 112),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2544 49),Z6308,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7013,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z4700,Z7764,(R u90 (R u84 Z905 84) 90)⟩,⟨Z1978,(R Z5816 u102 102),Z1978,Z1978⟩,⟨Z2755,Z6454,Z2755,Z2755⟩,⟨Z3540,Z7148,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3743,(R Z7313 u88 88),(R u1 Z206 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5123 u112 112),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2189,Z6095,Z2189,Z2189⟩,⟨(R Z2989 u26 26),Z6622,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z492,(R Z4052 u76 76),(R Z7523 u88 88),Z492⟩,⟨Z1516,(R (R Z5367 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2380,Z6207,Z2380,Z2380⟩,⟨Z3195,Z6909,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),(R Z4336 u102 102),Z7660,(R u15 Z728 15)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5634 u112 112),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2595 49),(R Z6346 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R Z7035 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1011 84),(R (R Z4917 u76 76) u112 112),(R Z7802 u122 122),(R u84 Z1011 84)⟩,⟨Z2029,(R Z5864 u112 112),Z2029,Z2029⟩,⟨(R (R Z2804 u86 86) u102 102),Z6494,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3581,Z7176,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z3771,Z7381,(R (R Z270 u8 8) u22 22)⟩,⟨Z1390,(R Z5168 u112 112),Z1390,Z1390⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6122,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3051 127),Z6647,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z577,(R Z4116 u76 76),(R Z7544 u88 88),Z577⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5394 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6232 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u122 122),(R Z6949 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),Z4464,Z7689,(R u79 Z749 79)⟩,⟨Z1896,(R Z5720 u102 102),Z1896,Z1896⟩,⟨Z2647,(R Z6378 u88 88),Z2647,Z2647⟩,⟨Z3434,(R Z7087 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1075,(R Z4953 u76 76),(R Z7832 u122 122),Z1075⟩,⟨Z2084,Z5942,Z2084,Z2084⟩,⟨Z2855,Z6540,Z2855,Z2855⟩,⟨Z3635,(R (R Z7214 u88 88) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z3828,(R Z7433 u122 122),(R u72 Z383 72)⟩,⟨(R u90 Z1433 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2330,Z6147,Z2330,Z2330⟩,⟨(R Z3097 u44 44),(R Z6672 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4262 u22 22) u86 86),Z7568,(R u79 Z656 79)⟩,⟨Z1655,(R (R Z5411 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6271,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6980,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4634 u112 112),(R Z7729 u122 122),(R u79 Z787 79)⟩,⟨Z1931,(R Z5797 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2706 49),Z6414,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,Z7116,Z3489,Z3489⟩⟩,⟨⟨Z1191,(R (R Z5026 u76 76) u102 102),Z1191,Z1191⟩,⟨Z2125,(R Z6046 u88 88),Z2125,Z2125⟩,⟨Z2888,(R Z6566 u122 122),Z2888,Z2888⟩,⟨Z3668,(R Z7247 u122 122),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,Z7254,(R u1 Z4 1)⟩,⟨Z1235,(R Z5037 u76 76),Z1235,Z1235⟩,⟨Z2134,Z6054,Z2134,Z2134⟩,⟨(R Z2907 u88 88),Z6572,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u72 (R u68 Z397 68) 72),Z3842,Z7454,(R u72 (R u68 Z397 68) 72)⟩,⟨Z1453,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1453,Z1453⟩,⟨Z2344,Z6158,Z2344,Z2344⟩,⟨(R u108 Z3116 108),Z6695,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z671,(R (R Z4270 u22 22) u86 86),Z7591,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5416 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6282,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6990,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4658 u112 112),Z7744,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1936,(R (R Z5803 u102 102) u112 112),Z1936,Z1936⟩,⟨(R u113 Z2727 113),Z6423,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7121,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7281,(R u1 Z45 1)⟩,⟨(R u90 Z1319 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2163 108),Z6076,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2956 113),(R Z6600 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3873,(R Z7508 u88 88),Z459⟩,⟨Z1491,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨Z2361,Z6190,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6889,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R (R (R Z4300 u22 22) u86 86) u112 112),Z7645,Z714⟩,⟨(R u36 Z1770 36),(R Z5599 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z7019,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z940 u20 20),(R Z4712 u112 112),Z7778,(R Z940 u20 20)⟩,⟨Z2004,(R Z5832 u112 112),Z2004,Z2004⟩,⟨(R Z2775 u22 22),Z6462,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3551,(R Z7157 u122 122),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,Z7334,(R u65 Z226 65)⟩,⟨Z1350,(R Z5139 u102 102),Z1350,Z1350⟩,⟨(R u108 Z2218 108),Z6102,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3023 63),(R Z6628 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4064 u76 76),(R Z7529 u88 88),(R u15 Z513 15)⟩,⟨(R u90 Z1533 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6219,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3202,Z6915,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),Z4360,Z7670,(R u15 Z735 15)⟩,⟨(R u36 Z1830 36),Z5656,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2610 49),(R Z6358 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3333,Z7046,Z3333,Z3333⟩⟩,⟨⟨Z1037,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7814 u122 122),Z1037⟩,⟨(R u36 Z2035 36),Z5879,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2824 63),Z6510,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z7195,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z3797,(R Z7399 u88 88),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1401,(R Z5179 u112 112),Z1401,Z1401⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6658,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4140,(R Z7550 u88 88),(R (R Z590 u4 4) u44 44)⟩,⟨Z1606,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1606,Z1606⟩,⟨Z2478,Z6248,Z2478,Z2478⟩,⟨(R u63 Z3233 63),(R Z6955 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4518 u102 102),Z7702,(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5736,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u20 20),(R Z6388 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,(R Z7093 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z1141,(R Z4991 u76 76),(R Z7841 u122 122),Z1141⟩,⟨Z2107,Z6031,Z2107,Z2107⟩,⟨Z2874,Z6547,Z2874,Z2874⟩,⟨Z3644,Z7228,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7262,(R u1 Z18 1)⟩,⟨(R u90 Z1262 90),(R (R Z5047 u76 76) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2142,Z6060,Z2142,Z2142⟩,⟨(R Z2911 u88 88),Z6579,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z7473 u122 122),(R u1 Z415 1)⟩,⟨Z1464,(R (R Z5340 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2349,Z6163,Z2349,Z2349⟩,⟨(R u63 Z3125 63),(R Z6700 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7596 u122 122),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5435,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6291 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4678 u112 112),Z7750,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1940,(R Z5809 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2738 113),Z6438,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7127 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,Z7290,(R u1 Z103 1)⟩,⟨(R u90 Z1326 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2169,Z6086,Z2169,Z2169⟩,⟨Z2971,Z6607,Z2971,Z2971⟩⟩,⟨⟨Z472,Z3880,(R Z7513 u88 88),Z472⟩,⟨Z1496,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1496,Z1496⟩,⟨Z2366,Z6198,Z2366,Z2366⟩,⟨Z3177,Z6897,Z3177,Z3177⟩⟩,⟨⟨Z718,(R (R Z4304 u22 22) u86 86),Z7650,Z718⟩,⟨Z1783,Z5607,Z1783,Z1783⟩,⟨(R u113 Z2570 113),Z6326,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z7024,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u84 Z952 84),Z4724,Z7791,(R u84 Z952 84)⟩,⟨Z2015,(R Z5843 u112 112),Z2015,Z2015⟩,⟨(R Z2779 u22 22),Z6478,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3559,(R Z7162 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3761,Z7355,(R u65 Z237 65)⟩,⟨Z1364,(R Z5158 u102 102),Z1364,Z1364⟩,⟨(R u108 Z2225 108),Z6110,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3031 63),Z6638,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4086 u76 76) u102 102),(R Z7535 u88 88),(R u15 Z525 15)⟩,⟨Z1542,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1542,Z1542⟩,⟨Z2401,Z6223,Z2401,Z2401⟩,⟨Z3213,Z6925,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z742 79),(R Z4434 u102 102),(R Z7677 u122 122),(R u79 Z742 79)⟩,⟨Z1873,(R Z5683 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R Z6366 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z7067 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z1063,(R (R (R Z4945 u22 22) u76 76) u86 86),Z7820,Z1063⟩,⟨(R u36 Z2042 36),Z5895,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2840 127),Z6526,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z7205 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z3813,(R Z7409 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1421 90),(R Z5187 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3082,Z6663,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R (R Z7556 u88 88) u122 122),(R u15 Z621 15)⟩,⟨Z1623,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1623,Z1623⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6961,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4604 u102 102),Z7714,(R u15 Z759 15)⟩,⟨Z1923,(R Z5749 u112 112),Z1923,Z1923⟩,⟨Z2684,(R (R Z6398 u88 88) u122 122),Z2684,Z2684⟩,⟨Z3460,(R Z7106 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z1155,(R Z5009 u76 76),(R Z7851 u122 122),Z1155⟩,⟨Z2112,Z6036,Z2112,Z2112⟩,⟨Z2880,Z6556,Z2880,Z2880⟩,⟨Z3652,Z7235,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3697,Z7270,(R u65 Z31 65)⟩,⟨(R u90 Z1268 90),(R (R Z5053 u76 76) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2146,Z6066,Z2146,Z2146⟩,⟨(R u49 Z2921 49),Z6590,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R Z7490 u88 88),(R u65 Z440 65)⟩,⟨Z1470,(R (R Z5345 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2353,(R Z6168 u122 122),Z2353,Z2353⟩,⟨(R u63 Z3139 63),(R Z6706 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z694,(R (R Z4288 u22 22) u86 86),Z7614,Z694⟩,⟨(R u36 Z1723 36),Z5453,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2541,Z6298,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z7009,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4693 u112 112),Z7755,(R (R Z887 u20 20) u22 22)⟩,⟨Z1944,(R (R Z5813 u102 102) u112 112),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R Z6447 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z7136 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3739,(R Z7309 u88 88),(R u1 Z199 1)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5116,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u108 Z2177 108),Z6091,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2986,Z6616,Z2986,Z2986⟩⟩,⟨⟨(R Z483 u26 26),Z3886,(R Z7519 u88 88),(R Z483 u26 26)⟩,⟨Z1503,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1503,Z1503⟩,⟨Z2370,Z6203,Z2370,Z2370⟩,⟨Z3188,(R Z6903 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z722,(R (R Z4312 u22 22) u86 86),Z7656,Z722⟩,⟨(R Z1812 u100 100),(R Z5623 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2577 113),Z6338,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3318,Z7032,Z3318,Z3318⟩⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R Z4912 u76 76) u102 102),Z7799,(R u84 (R u68 Z1004 68) 84)⟩,⟨Z2025,(R Z5857 u112 112),Z2025,Z2025⟩,⟨(R Z2801 u86 86),(R Z6490 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3575,Z7170,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z247,Z3765,Z7375,Z247⟩,⟨Z1381,(R Z5162 u102 102),Z1381,Z1381⟩,⟨(R u108 Z2271 108),(R Z6116 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z6643,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R Z7539 u88 88),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6227,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3223,Z6942,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z746 79),Z4452,Z7685,(R u79 Z746 79)⟩,⟨Z1892,Z5699,Z1892,Z1892⟩,⟨(R u113 Z2635 113),(R Z6373 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7083 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7829 u122 122),(R Z1071 u86 86)⟩,⟨(R u72 Z2066 72),Z5931,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z7211 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z3823,Z7424,(R u79 Z341 79)⟩,⟨Z1427,(R (R Z5314 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2327,Z6143,Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z6668,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4188,(R Z7564 u88 88),(R u79 Z646 79)⟩,⟨Z1631,(R (R (R Z5408 u22 22) u86 86) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6975,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4614 u102 102),Z7719,(R u15 Z765 15)⟩,⟨Z1928,(R (R Z5792 u102 102) u112 112),Z1928,Z1928⟩,⟨(R Z2694 u100 100),Z6410,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩,⟨⟨(R Z1177 u88 88),(R (R Z5023 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,Z6042,Z2119,Z2119⟩,⟨Z2884,Z6562,Z2884,Z2884⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3704,Z7275,(R u1 Z41 1)⟩,⟨Z1287,(R (R Z5077 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2156,Z6071,Z2156,Z2156⟩,⟨(R u49 Z2932 49),Z6595,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R Z7502 u88 88),(R u65 Z449 65)⟩,⟨Z1479,(R (R Z5349 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2357,(R Z6178 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3153 127),(R Z6710 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R Z4296 u22 22) u86 86),(R Z7629 u122 122),Z705⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z5492,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),Z7014,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z917,Z4704,(R Z7765 u122 122),Z917⟩,⟨Z1983,(R Z5819 u112 112),Z1983,Z1983⟩,⟨Z2761,Z6455,Z2761,Z2761⟩,⟨Z3543,(R Z7151 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3745,(R Z7316 u88 88),(R u1 Z212 1)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5126,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2211 u44 44),Z6096,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2990 u26 26),Z6623,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7524 u88 88),(R u90 Z495 90)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5368 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2381,Z6208,Z2381,Z2381⟩,⟨Z3196,Z6910,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),Z4340,Z7663,(R u15 Z730 15)⟩,⟨(R Z1817 u67 67),Z5636,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u49 Z2597 49),(R Z6347 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z7036 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z4918 u76 76),Z7804,(R u84 (R u68 Z1012 68) 84)⟩,⟨Z2030,(R Z5865 u112 112),Z2030,Z2030⟩,⟨(R (R Z2805 u86 86) u102 102),Z6495,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3589,Z7181,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),Z3773,(R Z7382 u122 122),(R (R Z271 u8 8) u22 22)⟩,⟨Z1392,Z5173,Z1392,Z1392⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6124,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3056 127),Z6648,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4125 u22 22) u86 86),(R (R Z7545 u88 88) u122 122),(R Z586 u4 4)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5395 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2468,Z6234,Z2468,Z2468⟩,⟨Z3227,(R Z6950 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z750 79),Z4468,Z7690,(R u79 Z750 79)⟩,⟨Z1897,(R (R Z5721 u102 102) u112 112),Z1897,Z1897⟩,⟨(R u36 Z2653 36),(R Z6379 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3436,(R Z7088 u88 88),Z3436,Z3436⟩⟩,⟨⟨Z1129,(R Z4955 u76 76),Z7837,Z1129⟩,⟨Z2095,Z5943,Z2095,Z2095⟩,⟨Z2859,Z6542,Z2859,Z2859⟩,⟨Z3637,Z7217,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z3829,Z7436,(R u72 (R u68 Z386 68) 72)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5319 u22 22) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2338,Z6148,Z2338,Z2338⟩,⟨(R u108 Z3105 108),Z6690,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4264 u22 22) u86 86),Z7578,(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6981 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4636 u112 112),Z7730,(R u79 (R u72 Z792 72) 79)⟩,⟨Z1932,(R (R Z5798 u102 102) u112 112),Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z6416,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7117 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R Z5028 u76 76) u102 102),(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R (R Z1203 u8 8) u20 20) u22 22)⟩,⟨Z2128,(R Z6047 u88 88),Z2128,Z2128⟩,⟨Z2891,(R Z6567 u122 122),Z2891,Z2891⟩,⟨Z3670,Z7248,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7255,(R u1 Z8 1)⟩,⟨Z1247,(R (R Z5038 u76 76) u112 112),Z1247,Z1247⟩,⟨Z2135,Z6056,Z2135,Z2135⟩,⟨(R Z2908 u88 88),Z6575,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3843,Z7470,(R (R u72 Z403 72) u88 88)⟩,⟨Z1454,(R (R Z5324 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2345,Z6159,Z2345,Z2345⟩,⟨(R u108 Z3117 108),Z6696,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z676,(R (R Z4271 u22 22) u86 86),Z7593,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5417 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6286,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z6991 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4660 u112 112),Z7745,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1937,(R Z5804 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2731 113),Z6426,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7282 u122 122),(R u1 Z100 1)⟩,⟨(R u90 Z1320 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2164 108),Z6078,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2958 113),Z6603,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z3874,(R Z7509 u88 88),Z460⟩,⟨Z1493,(R (R Z5355 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2362,Z6194,Z2362,Z2362⟩,⟨(R u127 Z3165 127),Z6890,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z4301 u22 22) u86 86),Z7646,Z715⟩,⟨(R u36 Z1771 36),Z5601,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2550 49),Z6318,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z7020,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z941 u20 20),(R Z4714 u112 112),Z7779,(R Z941 u20 20)⟩,⟨Z2006,(R Z5833 u112 112),Z2006,Z2006⟩,⟨(R Z2776 u22 22),Z6466,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3553,Z7159,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,Z7336,(R u65 Z227 65)⟩,⟨Z1355,(R Z5144 u112 112),Z1355,Z1355⟩,⟨(R u108 Z2219 108),Z6103,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),Z6630,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4072 u76 76),(R (R Z7530 u88 88) u122 122),(R u15 Z517 15)⟩,⟨Z1536,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨(R Z2397 u112 112),Z6220,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3203,(R Z6916 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z736 15),Z4364,Z7671,(R u15 Z736 15)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R Z5659 u112 112),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u113 Z2621 113),(R Z6362 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3341,Z7050,Z3341,Z3341⟩⟩,⟨⟨Z1038,(R (R (R Z4941 u22 22) u76 76) u86 86),Z7815,Z1038⟩,⟨(R u36 Z2036 36),Z5883,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2826 63),Z6518,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3602,Z7199,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),Z3799,(R Z7400 u88 88),(R u15 Z315 15)⟩,⟨Z1404,(R Z5183 u112 112),Z1404,Z1404⟩,⟨Z2312,Z6134,Z2312,Z2312⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4144,(R (R Z7551 u88 88) u122 122),(R (R Z591 u4 4) u44 44)⟩,⟨Z1617,(R (R Z5400 u22 22) u86 86),Z1617,Z1617⟩,⟨(R Z2479 u44 44),Z6250,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3234 63),(R Z6956 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4548,Z7705,(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z5737,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2678,(R Z6390 u88 88),Z2678,Z2678⟩,⟨Z3454,(R (R Z7094 u88 88) u122 122),Z3454,Z3454⟩⟩,⟨⟨Z1142,(R (R Z5003 u76 76) u102 102),(R Z7842 u122 122),Z1142⟩,⟨Z2108,Z6032,Z2108,Z2108⟩,⟨Z2875,Z6548,Z2875,Z2875⟩,⟨Z3647,Z7229,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7263,(R u65 Z28 65)⟩,⟨(R u90 Z1264 90),(R Z5050 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2143,Z6062,Z2143,Z2143⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3849,Z7484,(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5341 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2350,Z6164,Z2350,Z2350⟩,⟨(R u63 Z3126 63),Z6702,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z689,(R (R Z4282 u22 22) u86 86),Z7601,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5439 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6292 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6998,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z864,(R Z4680 u112 112),Z7751,Z864⟩,⟨Z1941,(R Z5810 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2739 113),Z6440,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,Z7130,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7291 u122 122),(R u1 Z104 1)⟩,⟨(R u90 Z1328 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2171,Z6087,Z2171,Z2171⟩,⟨Z2976,Z6608,Z2976,Z2976⟩⟩,⟨⟨Z474,Z3881,(R Z7514 u88 88),Z474⟩,⟨Z1497,(R (R Z5360 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2367,Z6199,Z2367,Z2367⟩,⟨Z3182,Z6898,Z3182,Z3182⟩⟩,⟨⟨Z719,(R (R Z4306 u22 22) u86 86),(R Z7651 u122 122),Z719⟩,⟨Z1785,(R Z5619 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2571 113),Z6328,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3297 127),Z7025,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z969 u67 67),Z4728,Z7792,(R Z969 u67 67)⟩,⟨Z2016,(R Z5847 u112 112),Z2016,Z2016⟩,⟨Z2781,Z6482,Z2781,Z2781⟩,⟨Z3560,Z7167,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,Z7360,(R u65 Z238 65)⟩,⟨Z1366,(R Z5159 u102 102),Z1366,Z1366⟩,⟨Z2229,Z6112,Z2229,Z2229⟩,⟨(R u63 Z3035 63),Z6639,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4088 u76 76) u102 102),(R Z7536 u88 88),(R u15 Z531 15)⟩,⟨(R u90 Z1545 90),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6224,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3217,Z6928,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z743 79),(R Z4436 u102 102),Z7682,(R u79 Z743 79)⟩,⟨Z1874,(R Z5689 u112 112),Z1874,Z1874⟩,⟨(R u113 Z2632 113),(R Z6367 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7070,Z3380,Z3380⟩⟩,⟨⟨Z1065,(R (R (R Z4946 u22 22) u76 76) u86 86),Z7821,Z1065⟩,⟨Z2044,Z5903,Z2044,Z2044⟩,⟨(R u127 Z2841 127),(R Z6530 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z7207 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z3814,Z7412,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5189 u112 112),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨Z3084,Z6664,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z622 15),(R Z4176 u112 112),(R Z7561 u88 88),(R u15 Z622 15)⟩,⟨Z1627,(R (R Z5405 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u49 Z2514 49),Z6258,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),Z6972,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4606 u102 102) u112 112),Z7715,(R u15 Z761 15)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u84 Z2686 84),(R (R Z6399 u88 88) u122 122),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3462,Z7108,Z3462,Z3462⟩⟩,⟨⟨Z1168,(R Z5010 u76 76),(R Z7852 u122 122),Z1168⟩,⟨Z2113,Z6038,Z2113,Z2113⟩,⟨Z2881,Z6558,Z2881,Z2881⟩,⟨Z3654,Z7236,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3699,(R Z7271 u122 122),(R u65 Z32 65)⟩,⟨(R u90 Z1271 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2153,Z6067,Z2153,Z2153⟩,⟨(R u49 Z2926 49),Z6591,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R Z7491 u88 88),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5346 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2354,Z6170,Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R Z6707 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R (R Z4290 u22 22) u86 86),Z7616,Z695⟩,⟨(R u36 Z1727 36),Z5456,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2542 49),Z6302,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z7010,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4694 u112 112),(R Z7758 u122 122),(R (R Z888 u20 20) u26 26)⟩,⟨Z1945,(R Z5814 u102 102),Z1945,Z1945⟩,⟨Z2750,(R Z6448 u122 122),Z2750,Z2750⟩,⟨Z3525,(R Z7144 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3741,(R Z7310 u88 88),(R u1 Z200 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5118 u102 102),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R Z2987 u26 26),Z6619,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z3922,(R Z7520 u88 88),(R Z484 u26 26)⟩,⟨Z1504,(R (R Z5365 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2372,Z6204,Z2372,Z2372⟩,⟨Z3190,Z6905,Z3190,Z3190⟩⟩,⟨⟨Z723,Z4318,Z7657,Z723⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5628 u112 112),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R Z2593 u122 122),Z6342,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3319,(R Z7033 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R Z4914 u76 76),Z7800,(R u84 (R u68 Z1006 68) 84)⟩,⟨Z2027,(R Z5859 u112 112),Z2027,Z2027⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6491 u122 122),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3578,(R Z7171 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z265,Z3767,Z7377,Z265⟩,⟨Z1388,(R Z5164 u102 102),Z1388,Z1388⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6118,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3049 127),Z6644,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z4104 u76 76),(R Z7540 u88 88),(R (R Z562 u67 67) u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5390 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6230 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u122 122),(R Z6947 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4456 u112 112),(R Z7687 u122 122),(R u79 Z747 79)⟩,⟨Z1893,(R Z5702 u112 112),Z1893,Z1893⟩,⟨(R u113 Z2636 113),(R Z6374 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z7084 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z4950 u22 22) u76 76) u86 86),Z7830,(R Z1072 u86 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5938,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R Z7212 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3826,Z7427,(R u79 Z346 79)⟩,⟨(R u84 Z1429 84),(R (R Z5315 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2328,Z6144,Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R Z6670 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4254 u22 22) u86 86),(R (R Z7565 u88 88) u122 122),(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),(R (R Z5409 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z6266,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6978,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4616 u102 102),Z7727,(R u15 Z768 15)⟩,⟨Z1929,(R Z5793 u102 102),Z1929,Z1929⟩,⟨Z2700,Z6411,Z2700,Z2700⟩,⟨Z3467,Z7114,Z3467,Z3467⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z5024 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z6043,Z2121,Z2121⟩,⟨Z2885,Z6563,Z2885,Z2885⟩,⟨Z3665,Z7245,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3706,Z7276,(R u1 Z42 1)⟩,⟨(R u90 Z1315 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2158 u44 44),Z6072,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2952 113),Z6596,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R Z7503 u88 88),(R u65 Z450 65)⟩,⟨Z1481,(R (R Z5350 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2358,Z6182,Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R Z6711 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,(R (R (R Z4297 u22 22) u86 86) u112 112),Z7633,Z710⟩,⟨(R (R Z1762 u66 66) u100 100),Z5493,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z7015 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z934,Z4708,Z7766,Z934⟩,⟨Z1998,(R Z5824 u112 112),Z1998,Z1998⟩,⟨Z2764,Z6456,Z2764,Z2764⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3746,Z7321,(R u1 Z213 1)⟩,⟨Z1341,(R Z5129 u102 102),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R Z6098 u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2991 u26 26),Z6624,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7525 u88 88),(R u90 Z504 90)⟩,⟨(R u90 Z1527 90),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2384,Z6210,Z2384,Z2384⟩,⟨Z3198,Z6911,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4348,Z7664,(R u15 Z731 15)⟩,⟨(R u36 Z1819 36),Z5637,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2598 49),(R Z6348 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7039 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u84 (R u68 Z1016 68) 84),(R Z4920 u76 76),Z7806,(R u84 (R u68 Z1016 68) 84)⟩,⟨(R u36 Z2031 36),Z5867,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2806,Z6496,Z2806,Z2806⟩,⟨Z3591,Z7185,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3774,Z7393,(R Z272 u22 22)⟩,⟨Z1393,(R Z5174 u112 112),Z1393,Z1393⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6126,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3057 127),(R Z6650 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4126 u22 22) u86 86),(R Z7546 u88 88),(R (R Z587 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5396 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2475 u44 44),Z6242,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3228 u122 122),(R Z6951 u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z751 79),Z4492,Z7694,(R u79 Z751 79)⟩,⟨Z1911,(R Z5722 u102 102),Z1911,Z1911⟩,⟨(R u36 Z2655 36),(R Z6380 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3437,(R Z7089 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z1130,(R (R Z4957 u76 76) u102 102),Z7838,Z1130⟩,⟨Z2096,Z5947,Z2096,Z2096⟩,⟨Z2866,Z6543,Z2866,Z2866⟩,⟨Z3639,Z7223,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z390 68) 72),Z3830,Z7445,(R u72 (R u68 Z390 68) 72)⟩,⟨(R u84 Z1438 84),(R (R Z5320 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2340,Z6154,Z2340,Z2340⟩,⟨Z3106,Z6691,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4266 u22 22) u86 86),Z7588,(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5413 u22 22) u86 86) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z6278,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6985,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4640,(R Z7732 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,(R Z5799 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2717 49),Z6418,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,Z7118,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R Z5029 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2130,Z6050,Z2130,Z2130⟩,⟨Z2896,(R Z6568 u122 122),Z2896,Z2896⟩,⟨Z3672,Z7249,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R Z7256 u122 122),(R u1 Z9 1)⟩,⟨(R Z1259 u26 26),(R Z5040 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R Z2909 u88 88),Z6576,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z406,Z3845,Z7471,Z406⟩,⟨Z1455,(R (R Z5325 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2347,Z6160,Z2347,Z2347⟩,⟨(R Z3119 u122 122),(R Z6698 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z677,(R (R Z4272 u22 22) u86 86),Z7594,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6288,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6993,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4664,Z7746,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1938,(R (R Z5807 u102 102) u112 112),Z1938,Z1938⟩,⟨(R u113 Z2732 113),Z6434,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,Z7125,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7287,(R u1 Z101 1)⟩,⟨(R u90 Z1322 90),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2166 108),Z6079,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2961 u122 122),Z6604,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z463,Z3875,(R Z7510 u88 88),Z463⟩,⟨Z1494,(R (R Z5356 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2363,Z6195,Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z6894,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,(R (R Z4302 u22 22) u86 86),Z7648,Z716⟩,⟨(R u36 Z1772 36),(R Z5604 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2551 49),Z6322,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),(R Z7021 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u84 Z948 84),(R Z4718 u112 112),Z7780,(R u84 Z948 84)⟩,⟨Z2007,(R Z5834 u112 112),Z2007,Z2007⟩,⟨(R Z2777 u22 22),Z6467,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3555,Z7160,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3759,Z7345,(R u65 Z232 65)⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨(R u108 Z2223 108),Z6106,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),Z6631,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4076 u76 76),(R Z7532 u88 88),(R u15 Z518 15)⟩,⟨(R u90 Z1538 90),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6221,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z737 15),Z4368,(R Z7672 u122 122),(R u15 Z737 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R Z5677 u102 102),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u113 Z2622 113),(R Z6363 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z7051,Z3372,Z3372⟩⟩,⟨⟨(R Z1046 u22 22),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z7817 u122 122),(R Z1046 u22 22)⟩,⟨Z2038,Z5887,Z2038,Z2038⟩,⟨(R u127 Z2834 127),Z6520,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,Z7200,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),Z3800,(R Z7404 u88 88),(R u15 Z318 15)⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨Z2316,Z6135,Z2316,Z2316⟩,⟨Z3073,Z6660,Z3073,Z3073⟩⟩,⟨⟨Z618,Z4160,(R Z7553 u88 88),Z618⟩,⟨Z1620,(R (R Z5401 u22 22) u86 86),Z1620,Z1620⟩,⟨(R u49 Z2509 49),Z6254,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z6957 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4590 u102 102),Z7710,(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R Z5747 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u84 Z2680 84),(R Z6391 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3456,Z7097,Z3456,Z3456⟩⟩,⟨⟨Z1145,(R Z5005 u76 76),Z7849,Z1145⟩,⟨Z2109,Z6034,Z2109,Z2109⟩,⟨Z2877,Z6554,Z2877,Z2877⟩,⟨Z3649,Z7230,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,Z7268,(R u65 Z29 65)⟩,⟨(R u90 Z1265 90),(R (R Z5051 u76 76) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2144,Z6063,Z2144,Z2144⟩,⟨(R u49 Z2917 49),Z6587,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7486,(R u65 Z434 65)⟩,⟨Z1468,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1468,Z1468⟩,⟨Z2351,(R Z6166 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6703,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4284 u22 22) u86 86),Z7608,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6294 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6999,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4684,Z7752,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1942,(R (R Z5811 u102 102) u112 112),Z1942,Z1942⟩,⟨(R u113 Z2743 113),Z6442,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,Z7131,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R Z7292 u122 122),Z194⟩,⟨(R u90 Z1331 90),(R Z5093 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2173 108),Z6088,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2977,Z6614,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z3883,(R Z7515 u88 88),(R Z480 u26 26)⟩,⟨Z1499,(R (R Z5361 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2368,Z6200,Z2368,Z2368⟩,⟨Z3184,Z6899,Z3184,Z3184⟩⟩,⟨⟨Z720,(R (R Z4308 u22 22) u86 86),Z7653,Z720⟩,⟨Z1791,(R (R Z5621 u102 102) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6334,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3299 127),(R Z7026 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7795 u122 122),(R u84 (R u68 Z999 68) 84)⟩,⟨Z2019,Z5851,Z2019,Z2019⟩,⟨Z2790,Z6484,Z2790,Z2790⟩,⟨Z3561,Z7168,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3763,Z7363,(R u65 Z239 65)⟩,⟨Z1367,(R Z5160 u102 102),Z1367,Z1367⟩,⟨Z2230,(R Z6114 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3037 63),Z6640,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4092 u76 76),(R Z7537 u88 88),(R u79 Z550 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6225,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,Z6934,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z744 79),Z4440,Z7683,(R u79 Z744 79)⟩,⟨Z1879,Z5692,Z1879,Z1879⟩,⟨(R u113 Z2633 113),(R Z6368 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7075,Z3412,Z3412⟩⟩,⟨⟨Z1069,(R (R (R Z4947 u22 22) u76 76) u86 86),Z7827,Z1069⟩,⟨(R u36 Z2047 36),Z5911,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z7208 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z3816,Z7413,(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1424 90),Z5190,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2321,Z6140,Z2321,Z2321⟩,⟨Z3086,Z6666,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R Z7562 u88 88),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z5406 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6973,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4608 u102 102) u112 112),Z7716,(R u15 Z762 15)⟩,⟨Z1926,Z5751,Z1926,Z1926⟩,⟨(R u84 Z2688 84),Z6402,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩,⟨⟨Z1171,(R (R Z5021 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2115,Z6039,Z2115,Z2115⟩,⟨Z2882,Z6559,Z2882,Z2882⟩,⟨Z3656,(R Z7237 u122 122),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3701,Z7272,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1273,(R (R Z5075 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨(R u49 Z2929 49),Z6592,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R Z7492 u88 88),(R u65 Z446 65)⟩,⟨Z1473,(R (R Z5347 u22 22) u86 86),Z1473,Z1473⟩,⟨Z2355,Z6174,Z2355,Z2355⟩,⟨(R u127 Z3151 127),(R Z6708 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,(R (R Z4292 u22 22) u86 86),Z7619,Z696⟩,⟨Z1737,Z5462,Z1737,Z1737⟩,⟨(R u49 Z2543 49),Z6306,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4696 u112 112),Z7763,(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,(R Z5815 u102 102),Z1977,Z1977⟩,⟨Z2753,Z6450,Z2753,Z2753⟩,⟨Z3536,Z7145,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3742,(R Z7311 u88 88),(R u1 Z201 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5120,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2187 u122 122),Z6094,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2988 u26 26),Z6620,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R Z3958 u112 112),(R Z7522 u88 88),(R u90 Z491 90)⟩,⟨Z1510,(R (R Z5366 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2374,Z6206,Z2374,Z2374⟩,⟨Z3194,Z6906,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R Z7659 u122 122),(R u15 Z727 15)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5629,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2594,Z6344,Z2594,Z2594⟩,⟨Z3320,Z7034,Z3320,Z3320⟩⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R Z4916 u76 76),Z7801,(R u84 (R u68 Z1010 68) 84)⟩,⟨Z2028,(R Z5863 u112 112),Z2028,Z2028⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6492 u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3579,(R Z7172 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),Z3769,Z7380,(R (R Z268 u8 8) u22 22)⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6120,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3050 127),Z6646,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z568,(R Z4112 u76 76),(R Z7542 u88 88),Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6231 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u122 122),(R Z6948 u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z748 79),Z4460,Z7688,(R u79 Z748 79)⟩,⟨Z1894,(R Z5704 u112 112),Z1894,Z1894⟩,⟨Z2645,(R Z6375 u88 88),Z2645,Z2645⟩,⟨Z3432,(R Z7085 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z1074 u86 86),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z7831 u122 122),(R Z1074 u86 86)⟩,⟨Z2083,Z5939,Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R Z7213 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z3827,Z7431,(R u72 (R u68 Z380 68) 72)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5316 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R Z6671 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4256 u22 22) u86 86),(R (R Z7566 u88 88) u122 122),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),(R (R Z5410 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4632,Z7728,(R u79 (R u72 Z786 72) 79)⟩,⟨Z1930,(R Z5795 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2705 49),Z6412,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,Z7115,Z3488,Z3488⟩⟩,⟨⟨(R Z1180 u88 88),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6044,Z2122,Z2122⟩,⟨Z2886,Z6564,Z2886,Z2886⟩,⟨Z3666,Z7246,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7277 u122 122),(R u1 Z43 1)⟩,⟨(R u90 Z1316 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2159 u44 44),Z6074,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2953 113),(R Z6598 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R Z7504 u88 88),(R u65 Z452 65)⟩,⟨Z1482,(R (R Z5351 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2359,Z6186,Z2359,Z2359⟩,⟨(R u127 Z3162 127),(R Z6712 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R (R (R Z4298 u22 22) u86 86) u112 112),Z7643,Z711⟩,⟨(R (R Z1763 u66 66) u102 102),Z5587,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z7016,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z935,(R Z4709 u112 112),(R Z7767 u122 122),Z935⟩,⟨Z2001,Z5825,Z2001,Z2001⟩,⟨Z2767,Z6458,Z2767,Z2767⟩,⟨Z3546,Z7155,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3747,Z7322,(R u65 Z221 65)⟩,⟨Z1343,Z5131,Z1343,Z1343⟩,⟨(R Z2214 u44 44),(R Z6099 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,(R Z6626 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7527 u88 88),(R (R Z507 u66 66) u76 76)⟩,⟨Z1530,(R (R Z5370 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2393,Z6211,Z2393,Z2393⟩,⟨Z3200,Z6913,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4352,Z7665,(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z5643 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2607 49),(R Z6350 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3326,Z7041,Z3326,Z3326⟩⟩,⟨⟨(R (R u84 Z1018 84) u88 88),(R (R (R Z4937 u22 22) u76 76) u86 86),Z7812,(R (R u84 Z1018 84) u88 88)⟩,⟨Z2032,(R Z5869 u112 112),Z2032,Z2032⟩,⟨(R u63 Z2814 63),Z6503,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7186,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),Z3793,Z7395,(R (R Z273 u8 8) u22 22)⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z6130,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6651 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4127 u22 22) u86 86),(R Z7548 u88 88),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5397 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2476 u44 44),Z6244,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3229 u122 122),(R Z6952 u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z752 79),Z4496,Z7695,(R u79 Z752 79)⟩,⟨Z1912,(R Z5724 u102 102),Z1912,Z1912⟩,⟨(R u36 Z2659 36),(R Z6386 u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3439,(R Z7091 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z1132,(R (R Z4987 u76 76) u112 112),(R Z7839 u122 122),Z1132⟩,⟨Z2104,(R Z5951 u122 122),Z2104,Z2104⟩,⟨Z2871,Z6544,Z2871,Z2871⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z3831,Z7446,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1447,(R (R Z5321 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2342,Z6155,Z2342,Z2342⟩,⟨(R u108 Z3107 108),Z6692,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4268 u22 22) u86 86),Z7589,(R u79 Z659 79)⟩,⟨Z1659,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z6279,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6988,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4644,(R Z7740 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z5801 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2718 49),Z6420,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,Z7119,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R Z5032 u76 76) u112 112),(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R (R Z1205 u8 8) u20 20) u22 22)⟩,⟨Z2131,Z6051,Z2131,Z2131⟩,⟨Z2897,Z6570,Z2897,Z2897⟩,⟨Z3680,Z7250,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37891 ok37891)
