import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 9150566928849641881624) (lf 14966579355) (lf 14966579355)) (node (lf 56630151012419) (lf 1008922871206674504) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808136231) (lf 7305649324896429572116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79791760605869320014209030) (lf 1026904287253135384) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005338427555) (lf 1035920280117411880) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 9372026973210245202010) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 7453250302382673575962) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 100059450884140) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 7305649318299359805448) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130777) (lf 7305793449980110340134) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972893719) (lf 1144050654123114616) (lf 5972893719) (lf 5972893719)) (node (lf 32439015923739) (lf 1117024657037197356) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 6125039685380314759180) (lf 69825498701915) (lf 69825498701915)) (lf 3244321))) (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 9372062965723380514840) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 1117018059967332424) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 7453367392674450538516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 125353654517788) (lf 1269899) (lf 1269899)) (node (lf 2751766537) (lf 9371765736944066543656) (lf 2751766537) (lf 2751766537)) (node (lf 62127843434569) (lf 9150666049822886068324) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485231) (lf 7453223284083444187168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 116557561364552) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 136347495383084) (lf 11879702697) (lf 11879702697)) (node (lf 14966907031) (lf 7453277314084833198088) (lf 14966907031) (lf 14966907031)) (node (lf 140203706269886) (lf 7453376411968333201450) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954912905) (lf 8412471985918548705304) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833775) (lf 8265060179407863906358) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 7453277316283856453644) (lf 140202833862863) (lf 140202833862863)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1026920777309929500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 8855446073854818779212) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355549855912) (lf 7231862349700968775702) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 647185) (lf 1035920282332479528) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 8633995053186144632872) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 5682263782215928414216) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 6494001601647080685604) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108257235077) (lf 981901276328181844) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328146415636) (lf 1035940071326973996) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769417) (lf 7969930263337716285448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 8191327243009885143088) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 1116976278525018136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 8855464076158700388406) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 6272568606372032331796) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391803))) (node (node (node (lf 188423) (lf 83572212072472) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 1080989262411497500) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362968260804) (lf 9371954912317672259668) (lf 114362968260804) (lf 114362968260804)) (node (lf 876589) (lf 8781587010278994346006) (lf 876589) (lf 876589))) (node (node (lf 1695879) (lf 128652189450284) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8634085125178692206632) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 7453160220494521352200) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 8191147092427720228900) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 1035953267681312868) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161174) (lf 1144034160575987756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454554264) (lf 5682272791614206427148) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227927)) (node (node (lf 2214846491) (lf 1053925882802536472) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 1117009263874179130) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 6051252713483388846100) (lf 15504023779) (lf 15504023779)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 9150593950447406153752) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347334) (lf 1117009263874179144) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007335) (lf 8191093040436098662420) (lf 15504007335) (lf 15504007335))) (node (node (lf 92919001391241) (lf 1080947482513244184) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 1144006672784916520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 9371972933313251541088) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 7969849208440028119066) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 981884780365135916) (lf 12819226795) (lf 12819226795)) (node (lf 14564352199) (lf 8191093033839028895752) (lf 14564352199) (lf 14564352199)) (node (lf 1720444884563640414) (lf 7674755353052736733222) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945329673) (lf 83567715778584) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1008906378532044854) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 7305631306099873546252) (lf 69825364451359) (lf 69825364451359)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 1026913080728420380) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1080992560946430024) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 7674737328758622568468) (lf 16711999717) (lf 16711999717))) (node (node (lf 42334217805837) (lf 139647037456412) (lf 42334217805837) (lf 42334217805837)) (node (lf 11342766245) (lf 1116985074618155048) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 9150666050922397696102) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 8191120068630932701216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013723795) (lf 123154631229512) (lf 12013723795) (lf 12013723795)) (node (lf 16174686377) (lf 119852807815212) (lf 16174686377) (lf 16174686377)) (node (lf 999917878626533526) (lf 7453340364479616499720) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3195139) (lf 8781559999676346351658) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 9371702677753190219800) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564833) (lf 8265096208204882935862) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 7453340366678639755276) (lf 14967070879) (lf 14967070879)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 3020234789) (lf 112155286896668) (lf 3020234789) (lf 3020234789)) (node (lf 8634004080183119200394) (lf 9150611993433217990732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 7674593214670058078230) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 1080956277062172683) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 8265096200508301541416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8855446076609906966672) (lf 6272559592575707807752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 1117009265149542484) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691307031) (lf 1144026463994478636) (lf 3691307031) (lf 3691307031)) (node (lf 12691900403601361141784) (lf 6051198665889813790732) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 7969903271426765963326) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 8043600154838469885976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7969669061156398088212) (lf 123710025113761) (lf 123710025113761)) (lf 3211583))) (node (node (node (lf 1237127) (lf 83572212203544) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 1117021358502264860) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968211596) (lf 8855491114249139077204) (lf 114362968211596) (lf 114362968211596)) (node (lf 827469) (lf 7010483408616565243930) (lf 827469) (lf 827469))) (node (node (lf 7600842271574581133446) (lf 136348770959404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8634103139577201721384) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 6272586614173472079880) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1117018060974129252) (lf 12282159251) (lf 12282159251)) (node (lf 450601) (lf 1117015860944044076) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 7453160222693544607756) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162395)) (node (node (lf 2080595991) (lf 8265060162915189489688) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 1144039658134208570) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7010483405318030360596) (lf 15772475619) (lf 15772475619)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 9150611964845915668504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 1117012562409111624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 8781397857995132813332) (lf 16577781959) (lf 16577781959))) (node (node (lf 756688309476966532) (lf 92368036757532) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786663461) (lf 7822239234749645635624) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 9150666047623862812768) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 8191246166121964421146) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 116557561364538) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1053942375476805676) (lf 16040583343) (lf 16040583343)) (node (lf 14967054487) (lf 7453232278088559411208) (lf 14967054487) (lf 14967054487)) (node (lf 14093884494345342271550) (lf 8191327237512327004198) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972959257) (lf 1116976278524887064) (lf 5972959257) (lf 5972959257)) (node (lf 11732696719070832476190) (lf 918834384642572342) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357382577569822) (lf 7231862344203410636812) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 100059182366748) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1144046255204073544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711999657) (lf 8191291198819703324692) (lf 16711999657) (lf 16711999657))) (node (node (lf 112709673787525) (lf 92368037019688) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121808009) (lf 981877083783888936) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901350691461298487312) (lf 5460866824533992112136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372022478413690945710) (lf 7969849211738563002400) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 136348502523976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 128649974579244) (lf 1466419) (lf 1466419)) (node (lf 1108007568218308758) (lf 8781532959386884407304) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3318163) (lf 7453367408067613327408) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 918817891967926296) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 7674755338759085572108) (lf 17114587295) (lf 17114587295)) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 6778298373) (lf 981901273039798300) (lf 6778298373) (lf 6778298373)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 7305766419586253045782) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302673) (lf 1144006673389568040) (lf 1302673) (lf 1302673)) (node (lf 128654538793098) (lf 9371900844932887904296) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107603027) (lf 7453151213295266594824) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7453250307880231714852) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 1053962168901124186) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1080980466318344236) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 7010429357724455305228) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 8191291221909447508030) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 9150404799263056248856) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 9150666024534118629430) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709957996704) (lf 6272586620770541846548) (lf 123709957996704) (lf 123709957996704)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 83572212432920) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 819747494782402600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6376005711) (lf 8412724223781565628506) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 7674566195271317061658) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9150620980841263448104) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 8191047997842755108872) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 8191327236412815376420) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768341) (lf 1117019160485757030) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120623129) (lf 1144039658134208556) (lf 8120623129) (lf 8120623129)) (node (lf 122610245001371) (lf 6493947545257412608012) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 6375596055) (lf 8043735262827291246616) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 1144050653250650170) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 7674566191972782178324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 8855491081263790243864) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933703852103) (lf 1117015860944044104) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 7453277320681902964756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 100064886702108) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 8486322021404397453352) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 9371981942711529554020) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485287) (lf 8781559990880253329434) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 136348502523962) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 4832313388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967005383) (lf 6494019600652427411464) (lf 14967005383) (lf 14967005383)) (node (lf 140203773386943) (lf 7305793452179133595690) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119307280507029) (lf 756688305114120216) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292319) (lf 1026920777310076982) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 7453232280287582666764) (lf 123710025195679) (lf 123710025195679)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 128649974349852) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 8855392030659290234956) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081577) (lf 7305631311597431685142) (lf 16712081577) (lf 16712081577))) (node (node (lf 112159649513604) (lf 954855489308098600) (lf 112159649513604) (lf 112159649513604)) (node (lf 792726454291169416) (lf 1116985074618269736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 6272523563778688778248) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 7674755349754201849888) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704458261) (lf 1026932874555457612) (lf 5704458261) (lf 5704458261)) (node (lf 12282388627) (lf 954875276826345516) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 7674755336560062316552) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7674755358550294872112) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1026904284635430936) (lf 32437539397651) (lf 32437539397651)) (node (lf 97322144410151951708749891) (lf 8855446061760190873654) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 8191291194421656813580) (lf 53332690018337) (lf 53332690018337)) (lf 3211577))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 92370051022980) (lf 1035947767908483100) (lf 92370051022980) (lf 92370051022980)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 7674728322658879438870) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 100064886702124) (lf 1433739) (lf 1433739)) (node (lf 3288703019) (lf 9150566937645734903848) (lf 3288703019) (lf 3288703019)) (node (lf 6107586579) (lf 5903633718300100444168) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 1035951068658057312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 1035947767908483116) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 7674512144379207122956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 7969930296323065118788) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 918817891968155672) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 125351037042746) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 1008889888475185176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 954855485616783400) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 6493992588950267789338) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 1008906381149601846) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 9371999924124690235432) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 6125057697579801018376) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7453277330577507614758) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 1117024658043895920) (lf 2214797335) (lf 2214797335)) (node (lf 8120508441) (lf 1144040757645852716) (lf 8120508441) (lf 8120508441)) (node (lf 122060489179290) (lf 7453178237092054122508) (lf 122060489179290) (lf 122060489179290)) (lf 3490077)) (node (node (lf 12819112095) (lf 9150539907251877609496) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 1035940071326974024) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 6272631656766815633428) (lf 15369789605) (lf 15369789605)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 8412724187497681911832) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 1026937269984591944) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400242012121219110) (lf 7453223277486374420500) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 84122371432581) (lf 1035911486239457304) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298467) (lf 1053934678895329320) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 8634103170363527299168) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 7453277323980437848090) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805715085) (lf 1053942377691824182) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 100060390408236) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 7453223270889304653832) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712122584) (lf 7453367402570055188518) (lf 16712122584) (lf 16712122584))) (node (node (lf 18143619751945) (lf 756688302966538264) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 1144046255204073516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034719) (lf 6272613637970259607564) (lf 53332690034719) (lf 53332690034719)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 92361929850908) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 1144039658134208584) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 7674728321559367811092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 128652189450268) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 92363809046568) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 9372026978707803340900) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 7453232291282698944544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013707411) (lf 119856096297032) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 139646432919596) (lf 132503030849705) (lf 132503030849705)) (node (lf 16577716375) (lf 7674638242969750470664) (lf 16577716375) (lf 16577716375)) (node (lf 1148553160883421374) (lf 7674755355251759988778) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307817394325) (lf 8633832914803465977880) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551833759) (lf 8412634131997808754742) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 7674638245168773726220) (lf 140202833862815) (lf 140202833862815)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1080963973643681820) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 9150593979034708475980) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549839528) (lf 7453223278585886048278) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 385035) (lf 1035920282600914984) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 8855355982071061905448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670284) (lf 5903624711100845686792) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974931) (lf 7231871364596804927524) (lf 974931) (lf 974931))) (node (node (lf 83572884127876) (lf 1026937272601968724) (lf 83572884127876) (lf 83572884127876)) (node (lf 1499191) (lf 1053954470104891436) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 5534689831825006821388) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 7453367415764194721854) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 1143997876691894296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 7305586274501646270484) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440955))) (node (node (node (lf 319495) (lf 756688309341978648) (lf 319495) (lf 319495)) (node (lf 125355601207428) (lf 1117018059967332380) (lf 125355601207428) (lf 125355601207428)) (node (lf 936861435992506508) (lf 8855464092651374805076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 925797) (lf 6051252716781923729434) (lf 925797) (lf 925797))) (node (node (lf 1433759) (lf 131950724382764) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 8855446054063609479208) (lf 3288703013) (lf 3288703013)) (node (lf 1794259) (lf 7674521149379438624776) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7453340379872779288612) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 1035953267949748324) (lf 10671562903) (lf 10671562903)) (node (lf 1107986125593821334) (lf 1026943867054456876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 6051207673089068548108) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 2214846487) (lf 1080947480969412632) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 1117015860944044090) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 6125039689778361270292) (lf 15772459235) (lf 15772459235)) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 8486529178191163850776) (lf 18143888220177) (lf 18143888220177)) (node (lf 12027736546106338197510) (lf 1144030862041055304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 7010510426915794632724) (lf 16577847527) (lf 16577847527))) (node (node (lf 6198790635083801870468) (lf 1116976279532273688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 819747495050919976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966972619) (lf 8855473106447699329120) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735787) (lf 8191237158922709663770) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456905) (lf 1144014369970962486) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 1008906378532012076) (lf 16040452267) (lf 16040452267)) (node (lf 14564352151) (lf 6272640657369000624136) (lf 14564352151) (lf 14564352151)) (node (lf 1720444884563640382) (lf 7969903258232626429990) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972893717) (lf 981868287690506264) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1026920777309962294) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 7453205258689818394636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 1053934678895296540) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1117021358502264904) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504023721) (lf 8191246162823429537812) (lf 15504023721) (lf 15504023721))) (node (node (lf 80999653353768227677749252) (lf 92368305225768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 1144006672785031208) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192777) (lf 9150666053121420951658) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 7453277327278972731424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 125353654517832) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 123151745351724) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108007568621060246) (lf 7305793433487435923464) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227907) (lf 8781587021274110623786) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 819738698689380376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819243169) (lf 8412670160794827784246) (lf 12819243169) (lf 12819243169)) (node (lf 140202699612367) (lf 7453367388276404027404) (lf 140202699612367) (lf 140202699612367)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 125351037042716) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 9371972922318135263308) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 6494019608349008805910) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 1080956278874701864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 8412670153098246389800) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898670224) (lf 6493920521460625080328) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 679987) (lf 7969741127546529169444) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 1144030862645379156) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 1008922871206674476) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 6124985642184786214924) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260685) (lf 8191264200311683235902) (lf 3260685) (lf 3260685))) (node (node (lf 119857371897994) (lf 8412535036313332006936) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 5903651739295679725588) (lf 123709622460577) (lf 123709622460577)) (lf 3244351))) (node (node (node (lf 1368199) (lf 819738704125280280) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 1117024657037197340) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (node (lf 827437) (lf 7231844337501482516506) (lf 827437) (lf 827437))) (node (node (lf 1187857) (lf 139647037456428) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8855464068462118993960) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7010456377123196321800) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7453376408669798318116) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 1117018061242564708) (lf 12282224791) (lf 12282224791)) (node (lf 450585) (lf 1053967664244621356) (lf 450585) (lf 450585)) (node (lf 1558295504352788506) (lf 6051225687487578062860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163)) (node (node (lf 4228112411) (lf 8412634115505134338072) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1117021358502264890) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 7231844334202947633172) (lf 15504007331) (lf 15504007331)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 9371972893730832941080) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 1026943867054456904) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 6494019607249497178132) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309946753158) (lf 92368305192988) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782949) (lf 8043600163634562908200) (lf 2751782949) (lf 2751782949)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 7674755346455666966554) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 123154631229498) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 1080963973643681836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577667271) (lf 7674593206973476683784) (lf 16577667271) (lf 16577667271)) (node (lf 140204310388959) (lf 7453277332776530870314) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972893705) (lf 756688303235072024) (lf 5972893705) (lf 5972893705)) (node (lf 11732696719070564040734) (lf 954863182198407222) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321435) (lf 7453223273088327909388) (lf 15101321435) (lf 15101321435)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 112155286667292) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1144050653250650184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081637) (lf 8191327227616722354196) (lf 16712081637) (lf 16712081637))) (node (node (lf 79174300680324) (lf 92363808899083) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879653541) (lf 1008898681950765096) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298454544) (lf 5682227753418909384712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 8191210140623480274976) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 136348770959432) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 131948912115756) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 7453376393276635529224) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711117960) (lf 954846689523761176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4765294659) (lf 8855419040162426601526) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 7969903243938975268876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1026937269984591900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 7453340372176197894166) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433745) (lf 1144006672784883723) (lf 1433745) (lf 1433745)) (node (lf 128654337392778) (lf 8412697174696010661928) (lf 128654337392778) (lf 128654337392778)) (node (lf 5704933443) (lf 7674512142180183867400) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 7674611236765148987428) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1080983766665396314) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 1117009263874179116) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 7231790286609372577804) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1008889885857628184) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412128323) (lf 9372026953419035902006) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 6493947549655459119124) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 954846692946640920) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952419553286) (lf 92362869407784) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 7969714100451206758426) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 954863185889493046) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9371981909726180720680) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 6051252706886319079432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2089207) (lf 6494019617145101828134) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 1117019160754192486) (lf 13745439023113) (lf 13745439023113)) (node (lf 335897) (lf 1053968763756265516) (lf 335897) (lf 335897)) (node (lf 120410684874907) (lf 7010456379322219577356) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 954875276826345544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 9150638986443679940632) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453641) (lf 1144037459110920264) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7969786154746709934100) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 9060286492) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 8633895973994342301736) (lf 2751782921) (lf 2751782921)) (node (lf 53331750412365) (lf 8855491123045232099428) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411994831) (lf 8191327230915257237530) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 136348770959418) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126824) (lf 112155286781996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967005335) (lf 7453250292487068925960) (lf 14967005335) (lf 14967005335)) (node (lf 140204243271902) (lf 7453367404769078444074) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88520954929289) (lf 7527028270378879615000) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325175) (lf 1080963973643829302) (lf 17114325175) (lf 17114325175)) (node (lf 15101321423) (lf 7010528436916257636364) (lf 15101321423) (lf 15101321423)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 131948911886364) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549855972) (lf 7453205264187376533526) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 139275) (lf 1008898684568207400) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 1144006672785145896) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 6493884492663606050824) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 7969903254934091546656) (lf 16175194289) (lf 16175194289))) (node (node (lf 5704491029) (lf 1035940073810214988) (lf 5704491029) (lf 5704491029)) (node (lf 100067571941522) (lf 981896874993221676) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 7969903241739952013320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969903263730184568880) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1035911484024389656) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 9150593966940080570422) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 5682272796012252938260) (lf 53332689952801) (lf 53332689952801)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 125355601207458) (lf 1117012562409111580) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912724082885) (lf 8634085149367948017748) (lf 114912724082885) (lf 114912724082885)) (node (lf 925803) (lf 7674737329858134196246) (lf 925803) (lf 925803))) (node (node (lf 1695883) (lf 112159514787884) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 9371927866530652176424) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 6051207670890045292552) (lf 1745107) (lf 1745107)) (node (lf 135255098540210) (lf 7453277329477995986980) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 1053962166686400556) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 7969660049559096819724) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 954846689523990552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 136347495497786) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 1008889885857349643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 981877083783659560) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 8855491117547673960538) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7453223280784909303834) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 1008906381418037302) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9150666016837537234984) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 6272631650169745866760) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 7969786164642314584102) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233367) (lf 1117024658312331376) (lf 48930482233367) (lf 48930482233367)) (node (lf 1405189058061467672) (lf 1080992560946429996) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 120410617757850) (lf 7674539165976971395084) (lf 120410617757850) (lf 120410617757850)) (lf 3522845)) (node (node (lf 14966595743) (lf 8412697165899917639704) (lf 14966595743) (lf 14966595743)) (node (lf 43435608825923) (lf 1053954470104891464) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369543845) (lf 6493992585651732906004) (lf 15369543845) (lf 15369543845)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 8634085116382599184408) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1053958868151468104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 7674584206371291693076) (lf 16040911075) (lf 16040911075))) (node (node (lf 92918464454789) (lf 1035911486507892760) (lf 92918464454789) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 1080956277062205480) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966989007) (lf 8855464099248444571744) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 7305766421785276301338) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 918834384642424876) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 7674584199774221926408) (lf 118761551593620) (lf 118761551593620)) (node (lf 2089087) (lf 7674728331454972461094) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 83565836730392) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814629402) (lf 1144050653250650156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701903) (lf 7010483400919983849484) (lf 69825498701903) (lf 69825498701903)) (lf 3293473))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 1008894837821472912) (lf 819747494782369820) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852041) (lf 1053968763756265544) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 7969876226739257507860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 136348502523932) (lf 1663115) (lf 1663115)) (node (lf 97318121824421) (lf 1026913080728567848) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750395977) (lf 9372063007504822370404) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 8191102054232423186464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 123154362794056) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 112155286896684) (lf 16174686383) (lf 16174686383)) (node (lf 16577519767) (lf 7969786148149640167432) (lf 16577519767) (lf 16577519767)) (node (lf 3162371) (lf 7969903260431649685546) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 8855193843688383250456) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019320927797406) (lf 8855355989767643299894) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967070927) (lf 7969786150348663422988) (lf 14967070927) (lf 14967070927)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 3020202019) (lf 1116992771199516700) (lf 3020202019) (lf 3020202019)) (node (lf 129207314768067) (lf 8634103159368411021388) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7231871356900223533078) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 1053934681110429736) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 9150503887250951602216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 6051198663690790535176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899))) (node (node (lf 954846693886673028) (lf 1035944471588290644) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309031) (lf 1080976068271767596) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 5682263784414951669772) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 7453376422963449479230) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 819738699897421848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 7453160227091591118868) (lf 123710025179345) (lf 123710025179345)) (lf 3506491))) (node (node (node (lf 581639) (lf 756688309610414104) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1144039658134208540) (lf 1368103) (lf 1368103)) (node (lf 114362968260748) (lf 9150611997831264501844) (lf 114362968260748) (lf 114362968260748)) (node (lf 925773) (lf 6125039693076896153626) (lf 925773) (lf 925773))) (node (node (lf 1695903) (lf 136347495268359) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 9150593959243499175976) (lf 3288702989) (lf 3288702989)) (node (lf 1728707) (lf 7969669054559328321544) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 7305793448880598712356) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 1053967666459263076) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 1053965465221333036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 6272568601973985820684) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 4228128799) (lf 1116976278525247512) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1080989262411497530) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 6272613642368306118676) (lf 15369789635) (lf 15369789635)) (lf 3457353)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 8634103130781108699160) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 1026940568519524424) (lf 15503777987) (lf 15503777987)) (node (lf 16040911047) (lf 7453232284685629177876) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 1116976279800709144) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 819747495990444072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8855491120846208843872) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 7453376403172240179226) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 9328721978) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 1026920777309929516) (lf 12819226791) (lf 12819226791)) (node (lf 14967054535) (lf 6494001586253917896712) (lf 14967054535) (lf 14967054535)) (node (lf 1720444884563509310) (lf 8191264187117543702566) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214797321) (lf 1026904284635299864) (lf 2214797321) (lf 2214797321)) (node (lf 11732412989545260630046) (lf 1080963973643714614) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658228184424664121374) (lf 7674566187574735667212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 1116985074618007580) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1144042956669141064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712081639) (lf 7674755343157132083220) (lf 16712081639) (lf 16712081639))) (node (node (lf 81000833945388945089052676) (lf 819747500218302504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653543) (lf 918826688061177896) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 9372026982006338224234) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762365821102) (lf 7453340377673756033056) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013756563) (lf 126452897726536) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 125351037042732) (lf 16174686353) (lf 16174686353)) (node (lf 1108004269683425430) (lf 7674728314962298044424) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3252619) (lf 7453340386469849055280) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134356) (lf 83566776385560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1450145) (lf 8855392018564662329398) (lf 1450145) (lf 1450145)) (node (lf 140202699612319) (lf 7674728317161321299980) (lf 140202699612319) (lf 140202699612319)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 6778331173) (lf 136347495497756) (lf 6778331173) (lf 6778331173)) (node (lf 8634058123378647646346) (lf 9371981929517390020684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 7453250300183650320406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 1116985075625295912) (lf 1187979) (lf 1187979)) (node (lf 95668988559498) (lf 8634031081983163662376) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898653840) (lf 7231790284410349322248) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1666396739890462770) (lf 8191102056431446442020) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558434312324) (lf 1008926172627337306) (lf 116558434312324) (lf 116558434312324)) (node (lf 93696104730988573316399126) (lf 1026937269984591916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272277) (lf 6272559594774731063308) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 8781560010671462629438) (lf 3293453) (lf 3293453))) (node (node (lf 119857170497674) (lf 8633895965198249279512) (lf 119857170497674) (lf 119857170497674)) (node (lf 8338874188302428700867) (lf 8855491097756464660534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 6051225691885624573972) (lf 123709958062288) (lf 123709958062288)) (lf 3277119))) (node (node (node (lf 1630343) (lf 819738704393715736) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1144046255204073500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (node (lf 630829) (lf 7305631313796454940698) (lf 630829) (lf 630829))) (node (node (lf 1140957193) (lf 100064886734902) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9150611973642008690728) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 7453178234893030866952) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 7674755351953225105444) (lf 2040055) (lf 2040055))) (node (node (lf 6715326495144419672198) (lf 1144039659006836836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 991287) (lf 1080989262411497516) (lf 991287) (lf 991287)) (node (lf 122610245066955) (lf 6125012663782550487052) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 6375596059) (lf 8855355973274968883224) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 1117024657037197370) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 7305631310497920057364) (lf 15772442819) (lf 15772442819)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 8855473066865280729112) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964805) (lf 1053965465221333064) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 7453250299084138692628) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 9328492572) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 8264961092519480180776) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 9372063005305799114848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 7969903251635556663322) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 125353654517818) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 1116992771199516716) (lf 1450033) (lf 1450033)) (node (lf 14564253847) (lf 7969741112153366380552) (lf 14564253847) (lf 14564253847)) (node (lf 140204310388927) (lf 7969786166841337839658) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88520954929301) (lf 6715371531134182948888) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251522628260181950494) (lf 981884780365283382) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 7674584201973245181964) (lf 123710025195727) (lf 123710025195727)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 116553870049308) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 8412670172889455689804) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175112361) (lf 5903651740395191353366) (lf 16175112361) (lf 16175112361))) (node (node (lf 918813498284261508) (lf 92368305455144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11342749833) (lf 1026913080728682536) (lf 11342749833) (lf 11342749833)) (node (lf 123709085573325) (lf 5903588682303826657288) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 7453367399271520305184) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946361877) (lf 139647037456456) (lf 1946361877) (lf 1946361877)) (node (lf 3959873587) (lf 136347495497772) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7453376415266868084784) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 981868287690637336) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 8191264172823892541452) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 1080980466318344220) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535388921869) (lf 9372026965513663807564) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 7674701301061115166742) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695889) (lf 1144006673658003496) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8486484150990983086120) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 7969660047360073564168) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7969759141945038684196) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 1117012563684425818) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 1144030862041055276) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272217) (lf 7305577262904345001996) (lf 15101272217) (lf 15101272217)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 1080947480969297944) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 9372062982216054931510) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709555343520) (lf 7010456383720266088468) (lf 123709555343520) (lf 123709555343520)) (lf 3457347))) (node (node (node (lf 40134926016521) (lf 981868290979348504) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 92363808931880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 8634103167064992415834) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 8191075029336124031002) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 981884783385329718) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8855491090059883266088) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 6125039683181291503624) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783927) (lf 7231889380094826070054) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 1080992562758418538) (lf 1677910037) (lf 1677910037)) (node (lf 991273) (lf 1080990361923141676) (lf 991273) (lf 991273)) (node (lf 122060489244874) (lf 7231817308207136849932) (lf 122060489244874) (lf 122060489244874)) (lf 3391773)) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 981896874993221704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 8191075026037589147668) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 9150666008041444212760) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964745) (lf 1053967664244621384) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 7453340371076686266388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 116557292929052) (lf 614411) (lf 614411)) (node (lf 3288670245) (lf 8855256902879259574312) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 9150639028225121796196) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994799) (lf 6125057710773940551712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 112155286896647) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 125351036928044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14161600663) (lf 7231916385199915925512) (lf 14161600663) (lf 14161600663)) (node (lf 140204243271870) (lf 7674728333653995716650) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119307817394327) (lf 7822176175558769311768) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114325167) (lf 1116992771199664182) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 7453250294686092181516) (lf 17114603743) (lf 17114603743)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3473779) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 136347495268380) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 8634058123372137234508) (lf 129206375243971) (lf 129206375243971)) (node (lf 131956832239784) (lf 6272631657866327261206) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 253969) (lf 1008898684836642856) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 7822338313941447966760) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085556881) (lf 7453115184498247565320) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 8191264183819008819232) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83418980732527781374738436) (lf 1053954472319729740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417829) (lf 1008918473160097836) (lf 417829) (lf 417829)) (node (lf 48933972287513) (lf 8191264170624869285896) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 8191264192615101841456) (lf 3227913) (lf 3227913))) (node (node (lf 32437673615379) (lf 1053925882802307096) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 5903633724897170210836) (lf 53332287299617) (lf 53332287299617)) (lf 3309881))) (node (node (node (lf 7231862348606289805445) (lf 9060286475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 1026943867054456860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 8855446078252865290324) (lf 112713566560397) (lf 112713566560397)) (node (lf 876645) (lf 7969885235038023893014) (lf 876645) (lf 876645))) (node (node (lf 1302663) (lf 119856096297004) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 8412724196293774934056) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 7231799291609604079624) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 1117015862219309152) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 1080983764853276716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762026649) (lf 8191020978444014092300) (lf 136903762026649) (lf 136903762026649)) (lf 3162391)) (node (node (lf 1279039888305586188) (lf 1008889885857742872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681079912863791333380) (lf 1026932871938015290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7674539170375017906196) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 1008889888743620632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 1008898681950535720) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 9150639022727563657306) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324303) (lf 7453232287984164061210) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 1026920779659116598) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9372026945722454507560) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 6493992579054663139336) (lf 118761551708356) (lf 118761551708356)) (node (lf 2039929) (lf 7453340380972290916390) (lf 2039929) (lf 2039929))) (node (node (lf 1677910025) (lf 1144046255808168048) (lf 1677910025) (lf 1677910025)) (node (lf 34638576115739) (lf 1117021358502264876) (lf 34638576115739) (lf 34638576115739)) (node (lf 999919527894007962) (lf 7969687071156861091852) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 10671579287) (lf 8486484142194890063896) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 1080976068271767624) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909249589412) (lf 7010501419716539875348) (lf 125909249589412) (lf 125909249589412)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 8855446045267516456984) (lf 14966841503) (lf 14966841503)) (node (lf 12027736542807803314182) (lf 1080980466318344264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007367) (lf 7969732111551181389844) (lf 15504007367) (lf 15504007367))) (node (node (lf 92919001325701) (lf 1053925885017407512) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 1116985074618040360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730831) (lf 9150612004428334268512) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 7453340374375221149722) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14026940557) (lf 1116992772206690358) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 954863182198259756) (lf 11745452199) (lf 11745452199)) (node (lf 14967054547) (lf 7969732104954111623176) (lf 14967054547) (lf 14967054547)) (node (lf 69826438225983) (lf 7453376409769309945894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677893641) (lf 819738698689249304) (lf 1677893641) (lf 1677893641)) (node (lf 1414162721943142426) (lf 100060390441014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 7231844329804901122060) (lf 69825364451407) (lf 69825364451407)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 92363808899100) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039078920) (lf 1144040757645852744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175128805) (lf 8191237155624174780436) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155085) (lf 136348770959388) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 1053934678895444008) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843418185) (lf 8855491124144743727206) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 7453250305681208459296) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 123151745351691) (lf 10403111059) (lf 10403111059)) (node (lf 11879653521) (lf 116553870278700) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568621060294) (lf 8191147077034557440008) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3187075) (lf 8191264189316566958122) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394313) (lf 9150341748868272947224) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564849) (lf 9150503894947532996662) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 7231979437793722482700) (lf 17114587355) (lf 17114587355)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 6778298403) (lf 136347495383068) (lf 6778298403) (lf 6778298403)) (node (lf 8043708269824413548682) (lf 8855464088253328293964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7453232285785140805654) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 1080956278606266408) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 8043735271623384268840) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080978823360118928) (lf 6124985639985762959368) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 7453232293481722200100) (lf 811091) (lf 811091))) (node (node (lf 116558434312338) (lf 1117009264881107028) (lf 116558434312338) (lf 116558434312338)) (node (lf 4228309015) (lf 1117004865827602476) (lf 4228309015) (lf 4228309015)) (node (lf 66526426767385) (lf 5903624713299868942348) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 7674755366246876266558) (lf 3195149) (lf 3195149))) (node (node (lf 86871821664394) (lf 7822239225953552613400) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235342531) (lf 8855473083357955145782) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 7674521155976508391444) (lf 123710025179297) (lf 123710025179297)) (lf 3162431))) (node (node (node (lf 1122439) (lf 83571943768088) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 1080992560946429980) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713499443340) (lf 9371972926716181774420) (lf 112713499443340) (lf 112713499443340)) (node (lf 925741) (lf 6272613645666841002010) (lf 925741) (lf 925741))) (node (node (lf 1695919) (lf 136347495268363) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 9371954888128416448552) (lf 3020201997) (lf 3020201997)) (node (lf 1728659) (lf 5903651732698609958920) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 7453367401470543560740) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985488019) (lf 1080989264223535204) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 1080987063388209196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 6493929530858903093260) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326231)) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 1117018059967332410) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 6493974571253223391252) (lf 15369789603) (lf 15369789603)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 8855464059666025971736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503843527) (lf 1053962166686400584) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7674593213570546450452) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 1143997877296545816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 7527091329569755938856) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 9150639026026098540640) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090799) (lf 7674737332057157451802) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 112159514787898) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1035927976698888236) (lf 16040452263) (lf 16040452263)) (node (lf 16577716441) (lf 7231871349203642138632) (lf 16577716441) (lf 16577716441)) (node (lf 1720444884026638398) (lf 8781559997477323096102) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48930482233353) (lf 1080947480969052184) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070832541726) (lf 1116992771199549494) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12913288357932668928030) (lf 7969714092754625363980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 1144006672784883740) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1117024657037197384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175128745) (lf 7969930269934786052116) (lf 16175128745) (lf 16175128745))) (node (node (lf 81000834017446539126980612) (lf 92368305340456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766217) (lf 954855485617012776) (lf 11342766217) (lf 11342766217)) (node (lf 101553901283135817486237712) (lf 9372063014101892137072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 7674701306558673305632) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 128652189450312) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026295952) (lf 126450682888236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108007568620961942) (lf 7969876220142187741192) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293443) (lf 7305793455477668479024) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 83567715909656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12752126112) (lf 9150539923744552026166) (lf 12752126112) (lf 12752126112)) (node (lf 17114587343) (lf 7453376395475658784780) (lf 17114587343) (lf 17114587343)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 6778363941) (lf 1026932871938015260) (lf 6778363941) (lf 6778363941)) (node (lf 8634058124478159274122) (lf 8855491109851092566092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 7453277321781414592534) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 1116985075893731368) (lf 1187975) (lf 1187975)) (node (lf 1053937981793255562) (lf 9150539916047970631720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7231889378995314442276) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 1026940571136852058) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1053958868151468076) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 6493920523659648335884) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 7969930293024530235454) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 8855256894083166552088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 123709958062240) (lf 6125012668180596998164) (lf 123709958062240) (lf 123709958062240)) (lf 3309887))) (node (node (node (lf 1122313) (lf 83571943997464) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1144050653250650140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 9372062998708729348180) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 7453205266386399789082) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 100064618414134) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9371972902526925963304) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369477) (lf 7674539163777948139528) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 7969903257133114802212) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1080990363466727526) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 1117018059967332396) (lf 3691323417) (lf 3691323417)) (node (lf 122610245066907) (lf 6272586616372495335436) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 4228112407) (lf 9150503878454858579992) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 1144046255204073530) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 7453205263087864905748) (lf 15772442787) (lf 15772442787)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 10805829785) (lf 9371981900930087698456) (lf 10805829785) (lf 10805829785)) (node (lf 40136939708425) (lf 1080987063388209224) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 7969759133148945661972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 100064618266652) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 8412535045109425029160) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 8191264180520473935898) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 128652189450298) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 1144014369366392876) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577667223) (lf 8191102041038283653128) (lf 16577667223) (lf 16577667223)) (node (lf 140204310257855) (lf 7453340383171314171946) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84122774184073) (lf 756688304174596120) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 1008906378532159542) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 7969732107153134878732) (lf 140202833862875) (lf 140202833862875)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 125351036813340) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8634031101774372962380) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711983273) (lf 7453178242589612261398) (lf 16711983273) (lf 16711983273))) (node (node (lf 112159850864778) (lf 954855489039663144) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879653513) (lf 1053934678895558696) (lf 11879653513) (lf 11879653513)) (node (lf 132505178595533) (lf 6051162634893771505672) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792661942320) (lf 7453376406470775062560) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46731190542357) (lf 1026932871938015239) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 139646433034284) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 1008889885857513496) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 8781559983183671934988) (lf 53332690018385) (lf 53332690018385)) (lf 3178809))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 1117009263874179100) (lf 125905424130181) (lf 125905424130181)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 7305793441184017317910) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302667) (lf 100064618266668) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 8634058103580927934504) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 8191020976244990836744) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 7231916400593078714404) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 1026943869671735392) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 1026940568519524396) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 7453151215494289850380) (lf 16711884953) (lf 16711884953)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1116976278525132824) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 112155286896698) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7231817312605183361044) (lf 1859683) (lf 1859683)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 1008889885857349639) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 918826688060948520) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989323) (lf 8855464095949909688410) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 6272631660065350516762) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 981884783653765174) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 9150638995239772962856) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 7453205256490795139080) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023655) (lf 7453250308979743342630) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 1117021359777448042) (lf 18143619768329) (lf 18143619768329)) (node (lf 991257) (lf 1117019159478976556) (lf 991257) (lf 991257)) (node (lf 122060489244826) (lf 7305604284502109274124) (lf 122060489244826) (lf 122060489244826)) (lf 3440925)) (node (node (lf 10805829783) (lf 8855392002071987912728) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839556) (lf 1026932871938015304) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789637) (lf 6125057704176870785044) (lf 15369789637) (lf 15369789637)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 9372026936926361485336) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852101) (lf 1080989262411497544) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 7305793440084505690132) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 119856096296988) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 9150404808059149271080) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 9371999957110039068772) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 6493992592248802672672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 116557292929096) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 131948912001068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577716423) (lf 7305703361494888349704) (lf 16577716423) (lf 16577716423)) (node (lf 140204243140798) (lf 8781532978078582079530) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119307280507017) (lf 8264898033328603856920) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 7822338321638029361206) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 7969759128750899150860) (lf 15101321375) (lf 15101321375)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 100060390408220) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 8412724216084984234060) (lf 129207314784459) (lf 129207314784459)) (node (lf 136354878750888) (lf 6493992586751244533782) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 385041) (lf 1026913083346157608) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 8412634124301227360296) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 5534689829625983565832) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 8781559994178788212768) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235091) (lf 1117004867103031372) (lf 117108257235091) (lf 117108257235091)) (node (lf 303125) (lf 1026932871938015276) (lf 303125) (lf 303125)) (node (lf 66526426865689) (lf 8781559980984648679432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 8781560002974881234992) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 1080947480969183256) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 8634103147273783115830) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 6124994653782087483412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035))) (node (node (node (lf 73735) (lf 83571943637016) (lf 73735) (lf 73735)) (node (lf 1026913085091496068) (lf 1117015860944044060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 9150593983432754987092) (lf 114912724033677) (lf 114912724033677)) (node (lf 876621) (lf 8191291199919214952470) (lf 876621) (lf 876621))) (node (node (lf 1433735) (lf 125353654517804) (lf 1433735) (lf 1433735)) (node (lf 3020251149) (lf 8486511172588747358248) (lf 3020251149) (lf 3020251149)) (node (lf 14295916739) (lf 7305586267904576503816) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7969786163542802956324) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 1144037459715145824) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 1117012562409111596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930329) (lf 8781316788803793485836) (lf 136904298930329) (lf 136904298930329)) (lf 3211543)) (node (node (lf 1302559) (lf 1026904284635660312) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1080976068271767610) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 7969687075554907602964) (lf 6913024067) (lf 6913024067)) (lf 3260743))) (node (node (node (lf 79791760605869319544422404) (lf 1026904286984699928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875314855) (lf 1026913080728453160) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 9150666044325327929434) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 7010528444612839030810) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1026920779927552054) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 9372062974519473537064) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 7231862342004387381256) (lf 118761551708308) (lf 118761551708308)) (node (lf 206716307161176) (lf 7674701309857208188966) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 1144050653854679160) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 1144042956669141036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 12819095707) (lf 8855419023669752184856) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1117004865827602504) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7231862348601457147924) (lf 1892455) (lf 1892455)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fe1aa83a4a1fb15341f7444f814a113a87dc06b060203a287cc08121020852879c1eb013243ca87bc345201943d61a5901ea1e70474878c34b20f943be164800f038143b63388c2ca1d700e405750e98b6a163a873d07f0f31438e236805f076e438a872c05f21c7106c20250dfa1be032a870c7ef095d405680a80caa1bf1d4c83f807c8eb31d6406550dd80be05dc0aa50db8c8e10ca7c0c5bb1f011cb602f872ca1b31d3c06550d7a01e09ba86ac17d203d20e642988390d99434e02f8295007a01e2868c37f0719433e83f87a2a19b05dc07a829905da407a865c1df2195407e02f905910221e44136800f000a407a82cc05f0e821d9482c5047a08e09ca865c70707251f3641687cca1931afc19750c78b76409606590250429431608e81e901360dfc1a581c1217e412c3b6502d802a032c8168728a18720443ce47d790821f5a3f1c7d10fc51d463a880ca9f03032c2598f810e9d4306840820ea17f04740a942c386fe0b0a7ffc06b1ffd42f642c87c190a61f0285dd04b0f0142e6416879aa16f0b1485ac0ab21671e74408874ca1631b7c2c08fc2a15f027c0829070a15b08842ea47318e621fd2855c30105091cde39b87fe9fff0c047ff50a9899a1702403c853100d429e8258798908f212442347578eae032a3fcc8530ff13eae3ca8fab0631429625d86c0a14707fc1d249cd86ee2732850c0490202019c830509f866a0e2c1c2509d8206410242ac85710aa3f8a84dc19b0121426624380e8a12f124c2d9509580960242849c1012085401606880d72009424603187550f1e032c33f8274a11f032c8168796a11b213c3ca508b809a3eda844c5c50a59421e116860104e9421606590472019420e420878ca1031e0483fc8410e7941e6031829920f141f603080cb2092056a3dfc8570f7d41ee3cb9053063941e601d8078a0ef21443a35075a0120c72839c10720e3014c05950638136018c1169063058a1e2c837c8510f2d411e823878ca0db018c8315043813e012405947338fc61cc606587330eb11c9e3c487910e4e1cc439c87e1208541ae3a980ca8e5b032c3a787530e4e1cb439c87dd2087410c03e50698766032c202875320cf21043ee50658f2220443f05063845a09ba830c16f0119417e1db840aa0bb05f48034fa580963e9282dc06101ee0a8c0be80cb0e9e1d4c393872d0e721d8482cc0790006054a82bc04d1f09415605583190e8e414e42887a0a0a30294827c48101d1413682480caa08b4114065504b90821d82824c761208f21043a950458eaa3e840a947a78e621e9a821c0070809410604f90048ebb213c3ae503f80c200f407a8177200f01e406590070e7140f6416876ea0773eb418c501ba0361e2281cc1e902a540de033808ca06b213c3c4503380ce022a818c8510ed51f6642787d8a05f032c3b5902d90a21d4280ad0150ead40ae031829704da083c3c4884f0ef940a6107902781964096803877c839702840e55023823e05b2810c763105a1e3a80fc15300f240763ae901b909e1ce23adc8510eb5098e0518262a033012480bc19b01193e6e0528f9aa02b09b4809c7310f2140461868362a01f1e4406587310ead098e18482d084b7096c00e8262839f02840e7500d845a09b20e7c127039d402e18c900981961e7c803c84f0e9d401602880b2a007034406983a4a00301ac1868fff845e0a12048c067012120ce035830d045e0a1a39ac73510653ff636f870b1ec73d8c37f4ffb803e00cc12c4ff9809e3dca7fbc0a1039d3fd6348871c9fe71bec0b2833706c13f0e2a084ab1f853fc62a787029fdf08e411d86da8e6f1cdc4264fed811206c27f5c20d0b813fa60b283629fcf1b8437f4fe5837607627f1c6df0e191eae42987aa9fc30cdc01a4fdf8dde1c0a7eec23500693f6e373870c9fb316fc3fc8853102d3f5e42a88570f5120ee41d86cc9fab12fc36047778eee1fee42487fa9fa71bac38e4fd1825a1b6a402c85710093f3e2b486cd1012212441d47ad90921eb27e6c32d064a03a22f8c02f006217c27e5c30905993f2618382ce9f8f0f942304fc5887e11827e1c6ff1f8316fc266c84710922062261c4c301aa13327dfc01b00620fba7dec23105993eee290851902613ee6033810b0562022a7dbc067056a02427dac12302853df61e18f7c9f67029424483c3089d3ec60ca8faf823e050a7d6c7891f57213c3cf47c7909e1f1a7d4c0d501ca08927cfcf9f0a593e9e03686f708213e960338109034202327d1c7df1f4320b43b146118822181c30886da9f3f07ec37985b29f3b036c0708034846b08cc11a86da8a531bdc294806d091210427cdc48b089d3e6624980e89f2f1b3c36a852a9f2b11b42584f93821207dc0cd82249f23042403381a701192036427880c9f1f065408f81449f1b1bac3814f8b8b923e2624284ca9f0f019c08582b1011d3e1603382b5011d3e0e3ec8f81909e1fba7bfc3050d5d3df60528489088d14be29786d10a513dee29585290dee3de27b6c0a5077a3db27bcc4831eef01b41dd84109eeb120c2654f7380ce04340474f7183f6172424285b29edf019c086808c9edb116c24084469ed70c2c1684f69846e0b32411c85310453d9e36c86d104fe0d8a7b2c6211eb93d8e4218f6190ae21520e4c12f03913d7e26f84e100693d7611b83070519310e25384ab1885) (ReplayFast.packedGroup 6 0x34a407b915902de41e439c884f0f2a0b1416a90711dc5127616c82c48197040c0349018811b1d84046878922ce0bbc065849d1cfa33b46bc8e811cde0a6404b82d7045a0b1481590f6893b07ac24e80630e7a346c6ce8ea701ee0a6401c81d3031a1d3e86080788e7b0264177837f045a0b2439e829921dd1d1e6d985151b5d1cf61778cf7229232f224ec09905de3bdc6888ea31b320dfc07b81d300720b5c3b140cba2be3a046ce8d1b204638540c381d51dee346c14c80f700c607ac04c803b05de41e439c873b0e7a213c42888410e9e1d1c3d180cb015a0c7c228846b0d6612748a28f22a2bf0bbc04d915f1cfa33b46bc822d01ee0a6416b8faaa2bf026c81182ef03d60dfc8b4822d05921e64420915ea2d733440ea8cbca2d3026c6cc8e0d05ae046c0ea82c70ede0702811c1f700d206548114789811a1e248b3ce831df21e36789809906fe0be4116878ca01b026408d81d103811e260468761201a346c3c483aea1f316f421290f8a2cb17b401a47899dee0a6407b806305de027c081915902de065470a834520f21ce4427878904da08a48388ed0a01b40341d751638a820dea3c6c2c90f3221043c6507383ca0a6407b822d00c6026c177809f030641e439c873d109e21043a787950f021e8c06582c5042a0c7c16a84a31cf641cc7495161830607448adc76b041d403604d82ef011a1d848ad822d22b205bc0ca915f10821e64164837f19da376c8ae901b2019457e177878d8f1a40360318345227640328aec0f720f1456e08182ef011a1d846888e7d00be03dc1bf915902de065470682a3007601e439c884f0f2a161a8acc1f722a701a40b6810322a5455e08180b2a2a7006c059c09f0165453e03481f7033605b2868c2f90f2f0264116837f05921e5c42887c903d60d14868408d8ec202341d7514981e20b5c0e9879ca287045c08f9053226f44dc0e981d11aad44de6c581d51bdd1e7604d837f05921e74408874d20a6000c05550f785de42fa877c79910821e3403182ef21ed42fe07d83189f573eac16250b5868a44f2830c2d705aa364a829c09b03d60dfc8a481c0a0870424821476b81361e0c3bf882d10a21e6c3b590eea057414c3cb408d80d207dc0cd816d003602323b1d0b5058d0236034819b021202323b0c76120c23bf47968e871e2e394c17681e9045a1d8c75680fb212636a40e9834902f240aa3b1c22d023a07a404c82ed00c61d8c6d482d7058a1e64420878d069242fa3b1c2ed00c60d2414b900d0f1e20b43b1815302ea427470e5061a0c23a0c77c8f131c9e02640f5837f05f208b41a5914ea0c30bbc8499157226e3a047268d9d03d604741a580f10f223b448308ea703a605e485dc1eb203e42ec1075061809a019c08490610696407c3b1882d0f1e454a3c8c06304520a44136879110221d940ad513785de026c1169143226e38da8a1c22d0136018c177834b22b20d2c116809b00c60bbc1bf9143059145666bc82d7058a450e8a18798a2af0bbc77b8e7d1c8e366404d81eb06fe047416b82c70f3a20443b881c103a6075475191559f4a38328a9c06305de0a5c136822704523b4415a8258a28721043c690bea26f0dfc164879910821e3403182ef227242fe14b900ca03f07ac031834b217d1d863b091431d0d3c36019803104c23f1c0a5476d804600c42084761a26e407c77c8ef71a2239f472391390729161e04d809f059208ac8388ec6872b04740f580f700be0dfc04d82ef0eda07141ca8f0d0ec205dc75181030b0d1d860f5805f05de42fc3b088410f9643422c3c16f02fe45347854395a0fa056c2c387650f9e0e523b6c05f0eda21043b090bf02ee05cc7519151a13a383280fd1372272407a8a5c5cb0995407e17c914b19da3a0c71b80f7053207bc866901f1cde05cc84e8ddaa2970be404c81eb22960dfc116914f85921e5c42887c921a1452e8a58f12a29b07ec2e38224a2970be40f58e4d1a36435614c90d4a2931dbc16451478b6642e6271857a8edf42e43b751458222131a89bd137228607ac89c91451df23bdc6888e4705de0a8c07b817d21a241643e7c8110f9d45160f582f9227645146908e4f1b4205f4076901ea28b0be40f5913d1c9a346c86ac0f721a944f617c806303d6434489e900ca2770a5c89d51439dfa3cb46948e5305da03dc14c817d228307a489fc349203d44f63c688410f9544ee14d8d20a2730d141a38e46a26f39f47438ced1d0638dc17c8299069603dc0be81ef203d1fb63e887ec9f7301347dc408b8096022a3b4c84f0ed144d680682bf207544ce243846482e304640b88152a26302841009120811f019c0474f87809a3e1a897c1f701d144b6117825ca11f423c1644f6b81463daa895c04f1edd44160319104a253042481b47558eaa032a862c0632189449e0858025003a4472892c1132247120c07451218226447e24280e8a23b0adc047501780d2405a045c1970115446e35a84aea233026c83e51178fb21ce2399c05f013a1ccc8715115822203a2889c4fb0289444685d8214a21f0edc86d5047a08e032a886c2f32019442e0899106a2131f6c3f4c8510fd1441e05182ff01d1112e052844aa20b0d1413a510380be032c3a7884f0e7201f400290d6a203043c11250498e0e16423eec0cb209205523a9c0cb0e9e1d4c42788410e721f7403d80070805)) (q (ReplayFast.packedGroup 6 0xddc43442c79b3203c47d28d1100720b1c0b7819500f2391c39c81e9023a1d740aa42c7a1823b1c02b81f90072017c07882d705d6026c18c80970f461e843cf907f20ee41bc03c807d015e0b1c0c9817d036e3c2c72387e71f1e12642a68f0902220892860c0f105ae026c85bc22b1f553cb61518d10877f0f041df86da905f01e480e901887f70e543e48ec6872b0cfc8a841838de6167438d408d811a0e540c183fb1e5a3a0c7898da1045a20bc75581d301de1e7616f879c905f3cb4116849d1c320bd41bf834305921e64841826d051e44ec250c1090342012c819449d83aa3c321fdc3af072a0a5c0468395093a3a040c18d9d06ba03c478b81eb01320bb40318343216e346c01c90c10f16404c81a882f20ee1d043ab879f1da201f403c846b063e42ac0c984a1015a3c94791845107f6433608884c4a18336741ae8d1b05da0d0c13682291da24304855c1d51c2a0654855482f807203c43c5878720ee08a417082530cd220ba860c03901e20bb41728096a16f04240cd903ba0763b44839c04d206d40ee07882ed04520b8481d826c893b0e541768183011a0d0c116849d1af20b5c83982c4893b08b4176849d20e71e64841829704d91e36841902a893b0b24162837f05ae36a20c1c3952126060c796878d1d0506260bb90188307424c1ca808d068612747408f171a3607ac14c80f703123a9c41a81831c9a3854028907302de066479290551e46421e08380b2a0e706341a1829905da421c136822920e5421e07b90130e82434c839d0ab1da106261ae8f1703d602641a1909d1c2a046c0c482291da21f26029915687f7171c2e58f2708e23c8a0c4d09d1c2a00ec07b829905da018c136878b20261d043ab87c9031201f43948f2507f6145479047c981ee0a6403c803722ad12761ca82ed212602341a1822d210e1f246948e871d5a0a6441a849d2056394c70e878b20de0b1416a8ee302ca42aa3e4c22d05da0d0c839829919da0dfc81c82c920de1f22839c22d05da0d0c815878b0f1e404c83787830f761d0416482c506fe0b546768e6f1cf603dc839883503ca376c71b90ab02de0664040821522c63a52855cf8b21231bec1af50878686424469482992056404c3a0909d210e3872848c343227608b4176902b0f16404c837874105920dfc676909d1bb6421e0c3915ca0f3421c1644f0d823641221aec35d0da60d922c3d06508090e5604683431cfa3bf477b8ef906fe0bd41ca8d9905ae0b1c3cd87cd20710e5673e8efd03d63bdc17a837f1df202341a1809f2126344407b83951c8e01a48488ea3071a41e43e48e0d20de014408f82c9044e08ac01a8ec70b0e02e40838f0ca12339f40f5837f02060bd42c390878f361f341c6507983c24582838c0632269415602f90f89f570bac7d5479d85ea1e72786c01f1e19025e04b9054a0c7018c86b504780c6411a82fc2fb212118460368610a0a7012c81b473388ea1cca393c0650e4d40fe0f1903e8a5314a4295504985ea414a161c09b0585215e177831e90a7027486d4851813a443a427c47f2091212617c90f290830194843483f88ee417a0b8c1e302e120f6036911c907701b4892483783c6437241ac1e3219920c623790e4905f025c875482d85e6418a03ec05f00f901e602f807880ff017c03f407b80be01ea040c05f0101070604c81c084db018c13640af812e02ba162c09b0589070e04c81c2838b02640e2440780ca101a202c065080902ae04b80aa885f0274217440380ca100a205c06508151026032840884e3018c138427580c609d2137c06304dd09ce031827282b701840ad415580c205520abc06102ad0566030815882a701840a9442d813a10b2218c09d086102b604b80ac8593026c1644433813a10ca163c09b058d022e034808a903f212441d47b590921ed23bac8530ee91cae420872a8fcf213c86c4725909e1c923e9c84f0fcd1ece3e987b28ef71f4c3bd481d903e2072405c81f10151ffe40f87fe8ef3207c3bc43b9906a0ee2414c83510511f9641a87e4904b20d4412472f90ae1cba3e8c7d11061204e3e888128feb1f443fa4811902220ba3dec8110f79203e416880e900720b440147bb905a1eea3c1c82d0f051ca642887288f0f21443c346cd907e1b323eac83d0d991cbe41b86cc87731f541dc40158e5e0052395c72b00291ca639480148e4b1c9400a474f81ea017c3a7503986fe07ac17a838c8307017c0f080f703060a6401d81d10e9d40ae031910ca03304740309038a01b07848064ff1820201248194fcb80d642aa7e4c6ed1fe13ef60518fc89f6b028c7e54f8b80ae3ed27bac0a31f793da60868f749ecb04447c54447814a111a05cc09f01713d760358f64850b01ac1424449814a1122226c0a508990a36035828c851301ac144428780d60a1a145c06b05150b3605182cc859f028c16742d181460b423cac0a31ed10b4e05182d2882301b4208416d80d205b2049c067012502d604f80b4816f027c05b41c9814207220e3c0a1038d073605081cc8f13043482b4763809e3e423b0c06b1eb91cf60248101206d032e1889098811b1d8404680cb1df9127607d822d01320bb40c190790e72213c3ca849c81970ebc78b822d1d0e026479682ed204638740658da901e20b5c02081d5216d032e74390231c3a3c5c11680991e5a0bb404f81030196) (q (ReplayFast.packedGroup 6 0x10743ea826f002610123eac5ff0faa3ca480bc49322d9278614b8d1b007201e439c90350fb20bb48a08e4d13c2006c0b685110a420d0c7928f2104da1074009840293c30a5c68d803900f21ce481a82ed2282393480b826d044e08a47688d1b04b2098431a85fb1eca436c78d8f23084227820cac2971a3600e403c873b20ee1ce481a82ed228239340fc809900c61f9c0ca917b003605b488a834304e506560ca8e1522ff07548bec0ad0cda02aa8bdc06305da026414b8d1b007201e439c87e7206a450472681f9202e09cc88ac5ff08d601a468d81f922f63c9c238847f08f63c8c7948f211ef20c4428a8f1b1e4a108c4389114a2f717fc23585211e4211bc23e8f231e521ae48b650178686408c70a833f202e3b428bcc4f122e545de1ac83510db51f5630085211e410ee61dc87d4a2e73eac8ab4f9986223e628a2c5e30cad405e1a1836d22893eae0288053202d1e462788e81021245cc7d58790a2eb419420451738096013480bce15067e3b423c8c4f1058e0a5c74082ed2252066c0d08e4d1c2a04741a49019202e1e443b28ed1202609b41138258a2e34084139501782360bb41a48791056a3b427d5c1e90e993e3e024810906921d3680b8e4c89e30b1c11684f105ae03c404d82971f5513c6163874d1af20a5c7c7816f22e213c40c6873d19d945c60b78103213a376c0c3886919d93e3e16391711f1d410e0cb90369f1f1d346bc8e6f058e0a5c8218ced1f1e1f2473d474d858e1d348b8c29701f608b404d82d91f5545be0cb8faea10310942de8081210208428b6c71922a545a61a490188e930b6c3a451678d6618f2163ce7d058e3bda798c107006e00fc7858f30a2c7120c262515da2ba11bc0368f34a2bf1f9c3ac87390fc6457a8a8d1510e8113c62788e6ea2c31094040515f80fa001c201515d88e245741038f3ca2bb11ac239915981d20c4479f50e18fce43828a9c3110d5d45463d3831ea1b7195c2f185ef04c11d36163829709e30b1c11682eb011a1d3407b84f121b6362c16b8039058a1e6483f8ebb00f11d1e03c8081007244746d8842508361d1a8a4c40108e2444e6d785211b69436e1d4808c89e31d3407b82c705d6023427890db1d77026c0c38def02de018c0c9817d1d7638ec101811f02da14441a185151d7a40ac75b81ed2026437286dc4f10e9a03dc163822d05d602347c78ea100a6452486b8e3b0406047c8a880d3020e3ae488981991d76109404087390e8240d43d3826d20da0d0c2ff83a50de60c7c38186b321b618ea889c1071d72047c029816d068640ac809874100f2020401f84251d6a444c75d51519f1e3a8402980b28edf07043b782c8a29313c43a682c7045a0bac6f7915d0e72423416c82c4a28b05b4017826104b218dc2fc8657143543be75c847308e23afc38c8ebc89e31d34163808d09e242740c390eea1f308d413050ef81ee0fec3e48e02a1cb41fc03e4eef89223dda278d0e50f923e3c11682eb21ae390c0ce81951dde380c8ae87390e7e40d4401826d22ae015477384f108460db42a450e58f923e3c0fc822d05d642748778e0322ba1ce481a826d0686454a7c7c0f705d60b547c7474d858e08b404d874d21ca43e46c582d701e23eaa87cc16f21f203ac0788cbd20e6364c19f8fa51aad43e6116809b21f2451465e50f982de042483990f8a28b0b5c7d550e58e9a05bc872873d19ed44d63c68798a1cb1d34873909d21c9439e081906182de21a23a6c2c70e9a03ac07890e71b1632f4830804d202e4472887c3b308094186078822d05d641846c982c50f32420c1368343223a0cfc8118d56a1e71bcc38d50efa1ae390c19f8dc48e9b0b1c11682eb011a439c8878d8b19ee0b5c16287992186420c3a6826d068643cc87790d71c76080c892c11f02d943ce6c5913721e637ba887c22d05d6443c65e82d7058a1e64861904b21061d341368343224a408c67081e9023a0552892ccbd22d643cc668510f9f4a042487c804d206e066c88e82d7221d447686b8d68a21f08b417582c521861d3486b8dc51ad201040ea80aaa21b124407450f9845a026c1fd8fab05ae364a879c0410155439e16390e700a2427467b8101206e43be0cb90eaa1cf439c8498cf6a0f70bac83d82c4a1d7435c71d50e7a1264396668833f0f92340a86ec47b0ead435e1a48f2da056408480c4869809240da163c2c71d4621a486b8f2ca1b702cc0a580b9020e3f1a86cc5fb07e5435e147829d1d8e013486b816f2115435e07d81e105d6391c6cc81d3041e1dfc83b906f05ae430605580050589391e080808e90d30b1c75180fb1c8e3444434805f01f60784175809b031a0fec7638053216e3834860803f1e0602cc0838f091e0e020439c873f0e821f9c3c187a7042a128c18f50c180be03ec175809b00f21ce439f87410fce1e0c3d380b3042a0c7c08384a31e1142de0f081d100761d3a859c5fb04b53c2e22f80b49e0f109420d8f0b1e0e13ec2fd83bb07e53e3e115803d058a439c03c4e47858e3a8c07d909310d336640e9809785ae0bac04d8097000a3eaa3a4c043045602ac85982c487f7026c16a90b6858f0bac04683fb1b320b5c07882c71e5a0a3c08484a11c1a075402080ab0e921d14825908d058a08ac763804d213640cc723816f06d24062163cd9901e20b5c17582c71c1a075402080968f43) (ReplayFast.packedGroup 6 0x1e746944efd85e61d2477e8f871dc53bf61798749045a12748628efd1e0e065c7dc8f211d413bde05382f3045a074c89b8cf71d5a012c1bf82c90f32412c80f8e3b2286065c0a14e1985e608b47878e191a520dfc24e8ef70591386617987491e123b8c158804d21363862791c3050d760cba784c2f3045a0dfc824849d218a0b2408b879921063c240cd914f1f720d0c701902b051e1282787c0a705e608b40ea8f0f1a5245ac0cac37f059206543cd4f0fa1a2387402584a103420a3c86b8faf1ca53c266e284a1051e44e48154e199c32394a783cf211bdd3bf67908e3a9def1e6c66881958f9a065270cd0d70eff0a3c047474b845a0bcc162879921060a3c24cc34520550b96034912e815702ac02142bd83d6078475640ab811a0bcc11680ab1b5204061bf81eb068a41e2055d0af2126340c69482932169010e0468e7d1dee010c68881011b320b9477e8ea303c2386418180ed0072017c04c874f041e0a3c3c0877f0f060a8483f907720623b1c03d80ab015a12643aa82f7057a3c3c80686bb1c1a0cbc3a581131e111266228846b09323c2408986bf098d3bf604683ab05c938660e983ab1d450b960218d11020236640768ef71cfa3bf417a837f05ca0e5470c8ea29e07039c262474b80ae10847838f02872b0eb404642e5820239f46cc808d03a60eb47514195a0720d0c81191388203010c6888101011a42bc1508ec6820302340218d111cfa065475182e5072a00f4080439583c21d3a0e0c37f05ea1da484681c1001e0b22172c10503a2410470641c186fe07ac0e04195811a42bc1ca8ec68087023477b819505ca366473e874b00863a8a790c2f506fe38623a5cd99051e3bdc2508e0d0e963c6e1d58efc8e971274113822b1d8e013412c42e5832a0a3c046810b0092023a0cace7d1dee065475190931b320234021c2e501de074c0f0804305b602ac3a58783041d3c4e181820722413be61038f989db71abc3568eab8bd2195a741c5bd0959393e89c90389c3307848ad4da18766100a0cac08d07560652690c68d01d10b967c38ec6858f042c43441959dee39f40468efd06fe424c6cc81951d8e0ac4026909b06ba44e45454195845612748aa4101a15e3b1a046c1951df23a0c789806305e6026404681011a4244ec0c6819302fa061c7558f3b1c9e386484e90231b420d0c28880ed20563cf428a901303da437479a410182de040407582c71d5606148298e18858f03ac0b78f20820305bc77c8f1305e642846d081011e4e3aaa080cef905e63c6c0b79128811b06547418f131df202340808d212276435c72783a91d56078416387d51b410b1e07a81e1040602641798063058e041c79c90b720aa386479d811f033205b41a182e521090b1e04f80f503c2080c034809905e6018c1638f351f6e1f9c39c807901023cc420d8f38858f027c07a81e101320bcc0318edb1e723cc406580791e7e1ce416387e69db703d40f0809905e6018c8ae87e70e72020421285151e75032e1018069019504060ca8ef91e260bcc741808d1e463aac7c2828f05263b6c02687891e72023c04880d301aa04046d081d3207611bc8148f34a07703f40f0809900c61f9c835877d209608448b485bd1c9e067c79d502988e211cc79e8f3f0e3218343588411078e195a7c2c1951e463aac77c8f131d06023486b8e4f1f0a03ac07780fd1b423ce40249037032e386419f87891db53e3e2ff84109f0b3be474190d71c9e3aac0f0809905e6018c7c78197033e386479d81d1205236843a48edb20763c6c7c2503b833e3cec0868f390b7a08443be82e50fcd40a6101806705e6018c04f810120523cd481d87e70efa084429085b91e7940ee101846b01d20c4479f82c788fe0b1a814c2f300c640a47dbc46b08fa45627c7cef91d063aac179873d1b423c9e0e98f1b0e923edc76d4f23832a3be40848f23051e0a4c76d8f25809a023a791c109032a3c4c77c8e8321ae393c0cd8f219f4a40dc70c804d067e3b6a78dc04b009a386476d84f183aa1d22172c46f08e23cd4163c5211e79065604682c700c60bb42788e8101320a5c0ca82e51a3603dc0c6819302fa061c7538f251c9a385484e90231b3a0d0c1ac83510a2200e428585151e4e1b6c79081ed08f61d5c3f390130e7209b403e8229082e3b4478d80570bf213ec4f0c3bf07e50b960b782971d020264176806305ca3a9c07d81e1030a06440bc8e151e4a393408f820302da144428a83431e4e3c8423d8757202609b4114908b1da10b968738d9d021205bc14b82e51c9a40ec084816f0686453c3c8c01b206d0b960ba8fa51c29065616384f1052e3a040ca8ea703c20b9468d87911b3a1f5601c81d30e9d1e4603182ed01320a5c07d81e1228239343c88f231f56421a3c8d0551e4a14447938471218d0b967538e810f223a0475380fb05da0a5c0f081d3041e1e143d382e506311e466ce82ed052e1e448b48e4d03c203ec39e81971c2a074410787850f4e0c64333831e8f23078407d875d0efa083c0e9874da12636720cac2c709e20a5c74082ed032a03ac07f80f101ee3c8c6ce8d1b00923e3c3a690190eca404c13682290f123b420cac08d03f20b1c27882971d020bb43c88d1b228239348bc8d9d007201e439c87410fb240d43d38195018e07b479389e1033a3c9468d829705da0c7c35985211e42)))) (q (q (ReplayFast.packedGroup 6 0x1c6a055c0ab011a010c05681711d020a6c16f8d9d07563a9c0f087d485bf04147d580b282e302b40558e810086023478b82f905360d148a082bd1c9a3b440b882f905360d1415e8ed1007601e439d9077215e45fc6ce41719c2a05c46ce803900f21cec83b917d03a63a9c855902282e30be414d834502e20af611490d3203609b2056c08d074e02b20e0c491082102b604680ab1a36010c0568293057902b6055808d1a36010c056808d0156010c7408f1705be07047688fb9009a0ac46ce834502160ee475381d3217639343ce8161144907061a282f9045209b43c78fa1203e3934085833f0382385216fc0ab1b3a010c0468e81060a3ca478b834503d60be4085809900c60c8416f8ed1009a0ee475381d3041e1e043c2877d21061f3c3f382730cfe0e4a1dcd09b09420d7470a81d514490b7e1a282f9045209b43c78fa1203e393419f808b1c2902b60568d1a857b3e1c76840ad9e2e042c74080ad02e342bc76840ad80920d1417c822904da1e3c7d0901f1c9a0cfc8218e148157010c04680ab015a05c415e8d79053600e4179822d00f21ce484682df05890af614d8171057a0ee4082809f06060bcc81a902b20da0eac1a48e6f1c6e079c1c08e970926123c74c86011d190af6082809f06060ee4179809b00c640d43f3902b08d60d241c08e3682e30a6c15e81ed03c2077c18182f307a60eac0b88d8b1d7a00e403c8739206a40ac8368343074a1c6475f86010a423ada1e9c2bd0756041404f81ed03c2031c0ef830305e605c475e806907023e64789848f1d7e3ae475b860108361c9c83642bd85360af418182f30136018c1d5840101a2044c1e9849b0072362c6d890551b6614443a38db50e7211c43f3449b845a0bcc2ef82c90136018c03c87390e7e40d43f38783205641b41a183a521de1f541078db103724524392440185e60c0c04d806309361ce439f90350fce1e0c815906d08d60d0c2ff83d304060e041d2802902da100401f8039007636ac6c58d57042a06646d990550b7236c46da8f790e3236bc23e8db688030c0c11682f30bbe0b1424d8739206a40ac1a182c907a6080c031809b0fce11ac1c0802902da1cfc3c182df05e640d4836806301361f9c1168d8b216e083c10a8d57037206643928db3080216e488943d385e644743ea83d2893701e424d803f007236ac15990b28937434c03c80391b250af61d5829b0606027c08282f300c6026c15e87390fce11ac1c0875d07a6126c85b876a8937041482043d3a28238ea1c0c069040603a215ec29b020a0af2056c0ab015a023402183811d0e0a6c6bc803900f21ce481a849887731ce486990af1cf50e06743829b020a0d1481590130e820af603c803701650846379859d0e3d02b6055804305e6026c031808d015a04140878113057a08446d48ead1e8e00e40e9829b21ae420403c8e531e921ce428887e708e23d2a108c2bd05e608b41bf82c90536177a056c0ab00860a6c05641c38e861fd425941bd9b261274701413d840a05b2056c0ab00860bcc116809b00c6023472181c303d60af41088da9007201e439c873b206a423483b875b20560b241628343036e06f416d9023015a1c947718e1d08a20ec409e84ed07a63d0c02d85fb07e908460f582bd213a387419f87c91dc5070e04680430156390c179822d0136018c1dc85df05920dfc1c08da9007201e439c873b0e7e40d43f390770eb61e0c815906d08d60d0c37481c31c3a408c75681d3015a084422885b509363d1c35f84c883871da40e145df85e6026c031879920de41fc841875100f20204836846b007e00e41ff85ff1b563ddc6d743b9811a010c0558e430772177c75690b7208238722efc09f00d20bcc116809b00c607dc84e8e1d023600ec03c8739206a1f9c392906d08d610040748f45060a3d34290847f1e950ee6179822d0136018c1bf82c90f3241bc857907f21061d448698079010241b4235803f07fe17fc7738f771dd5070e08d81d50e4a070c056813d0bbe100426b83d30771390e179822d1e12394c1bf82c90f3241fc86980791c8600e47834f0985e64502783d0af1ad102ae04683a701553a4e34f871a9c330d240a94dc5875639ba449c6b30d011e7603382b1112603a4515832f0d1a19523b7c019011d1dae8b48dc48e8b1a2c32a41c18096410a0d2c2931d4105c60f081e91c7502ae02182f3045a026c031808d0156042c082810f022633b46948cf7197a0af469c837f03a61dac3b782c903820844001906f0e8a1d4424d80ac8157010c179822d0136018c04680ab1d0e33b43ce8e6f03ca424c6bc81711c6e06941a2820f0f021e143be878321061f3c3f38275072611ac2ff870520be3a6435d8f7e834b075c6ed804b22dd05c68498d790f3a39bc1798063069606946ed81d702e21d7c83b906f05be43020d2c34b212635e43ce8e6f03ca0bcc04d80630096386473d8fb9034a3a543c4883d1d263a342de846f20493bf63c78ef79f42056270cc2f3045a0b6c162879921061dfc815479d85e608b48498d791c3238dc0cd8fb91cf60b6c3ce4e1985e608b41a581ef1c32376c250828f056240ac73d878b05b641bc1624e1985e608b404d8063008204640a9875f0eca3e8439490130eaa0ec413a846b080217fc2088e8c8f3b0a4c1628345226902ae021822d011a02ac70c8ef71dfa) (ReplayFast.packedGroup 6 0x3f8a69fc3e50bf934f625d85d49a771bec0b283609a73178c3284d33887e15d2694c6fb02ca1544295477b90021dec0ed4d1b89a2344640487fb09e9340e2f385e5006933de26e857499db07fc0e34ce189821742668c69701d132f60ff808a90d304b40e347db86123dd23eac333070d1e7624284c101d11e5e268856a8eff0c24851476b80c61f84833901320d6002c1374769813a11e43f3475b813e040c074474d8036096205ac0550169112e225844f077a11a23a5d0770fb51cee07c80ed01ee368a30ec4050bbf445c03e456f83f6044488f44f180c220fc7d1815a893717a43284401807e105c20283fda22e01ea1dcc3050d7a121c3554395824e453a16fc5a509c615d2109c1fd024e071a0e4c56f039106f6379871c834b0acc8644195868e054a0b8c10b009e05c208dc5fb07e1040627185930ae903ce0b68511036502be090808d83ea071a022c0f3008a1164057408b838e072c097857480e30b54115907a8087023402180710116346c1d6818d1d4d02ae19780e7098d022e0b7810b075a3a9c0c290531c2901ce04c806305f207ac80a4071808605bc046808b032a03ac06080ab00e201cc07a80f901da04047378eb91b16027c16f817d042638ec756811f0606032c1c082031d7e120c0b68eb7068618048ba902a820304046bc909d030e376a080c11b213a084c1fe40ab832a03ac021816f072a02ac6768e6f01de21a46bc40ab872a065406080eb01160bcc021816f011a02ac0de83b919ee0404077830302f232f40d28ce1013e047c10180cb02da20ec69f83431a6640ac3008793105a1f44333868087730654075804302de414a0dec16f09e23ee4075816f206e012424d81bd01de177a055c395032a010c0b7808d077202ac67b80fd1a710ee61dc80eb02de21a4278439588020e547d28cec872b0e54200c04302de02342008ced1bb63ee439d4401832a03ac0458043011a0eac179816f02023ee4049828f08010e56045808d07563e940804195808606541ca861d031a39ba30ec395032a022c021861d0086022c0ca8395031a084c75647498bde459230ec2f30536063475d43d38c2e187436d42df830e06346f7421385360b7a08dc3ab05e6046c0c38e1c832b022c17980630136010c0b7808d032a0f4c6768cf703c213c41098113020206440bc83031a76338408f82030a2205b469e83430a2a34cc23d8757202640ac420828f1a7e1af4197421383c20bcc1168063013634e40c881791a7633842888d3d08e216ec3a887e70eaa41bc3be880f0592162c0dd82128e8f0d2c81c44f199ee061466843d3811a042c045804302de414c1e942df85e60b7a1e9c3d31cde06146ed43d382de3ee408582f320c244dc0de87491c06061475041bd9aae06146c5419581160bcc1168043011a0f4c0ca81bd19da0eac08041bd837a376c0ba818b1c6e3a542e58f9287a7023404582f3045a0f4c0cacfa5032a33b2080c2f3045a04020cac3ab032a34a2250c59d0b990f4e046808b045a018c021816f09420f4c6768cd1031634ec087914d1a7a0eac0f68471017634a21e9c08d008605bc7dc83d30e76376a1e9c08d0086022c0dec16f1f721d1c1d582f308020f4c0de8da909e23b8a0dec22d052606f23a3c10f20c112860b78d391c5a3ee419f8eec8117010c0458d11072a0634751449d878e0f1436d42c78fc6100a045c08d008605bc0859053011502ee04d82f506fe423a055c10b20a5022e0218e0d01160614751408b811a010c0b78fb91d8e383473e822b0116366424e8f1a811705bc16340438156010c0458d1b01ea03b475391731b39022e02180ab072a3a9c077874c808702ac046808b01ea010c1d68e6e808702ac04580ed01ea02fc021808d017612846c5472b901e163a394c29b2055128608d83fd875636a208dc29b05bd02ee05580eb208202ac0458043011a0ff414d8303013e03e407a822d017602fc0758063075637bc75c811b007643ac10180cb10763afc75b860120da1e2c39483b31d6a015478543fd8156022c07c80f5008608b405d80bf00c602341ca8ead1bde3ae41bf811b00760b243cc907f21061cac85783b11d420a5403f906d07fa17fc75b81a189061042045c0ab008602340458ced03423a1c8498d7901de37120d0c747212635e40778e6f034212847dc8e7b05b61d2a3a3cddb1f0e1cee19f8e7a811702341d3808a8cff136c27e45df867e3a821dcc3b901de03f46d843b99b1603cc75c41a5851e43220b8c2b7011d022e055804302e206941dc85df011632f40778cf6877305c4021822d015602fc080805101d6022c3bf90d72086394a045c22d017e03ac1bf82c90f321e6c84187cd09320a3c0458e4e834b05c40468043045a02ac05f81a50203040469441a5856e12820b8c043045a02ac05f808d02e206943cb8e1d1f0e0ee22efcda901de3ab224dcdef01de355a200c2df1c3a0ee619f8ee285bf08b416f41a59a523c34668417182e20ee489b90af07a607440d243d38526380a1dcc171051e08b478783b907a632f46d4909b052601340de43d3851e42bc1e982931a050f4e024909a877308b41e990931b520ee46b443d3845a34a467083b986fe407c85382c882e30ee411682df02e10ee61dc8f0f212642d46d443b9845a34a416fc37f068a44d416441719c3a074475640ad8d2a)) (q (ReplayFast.packedGroup 6 0x28c015896b07e6226243ac8d9012a23a44368041127e25244ae80db01b2033404f802d0032028c015893307de131425283d50f6a3c746d6828505ae0b6c79982a51dd11ed625283d51e0a0d2472c46e99c820d2476140959f9202544518894812b23dc436804101b6036406b80cd005200647a28703044a05143da809503760e944a686e9128221d44918de9041a04dc4a984cb095637c23dac0a1013e254479a83490f6a36ea374c0d7019a00a400c88dd1f921c0c11281450dd123ee05280a10af123de06c802b050a18c414648f3814a027c01680191206036c06680a5013e18cc7a4486d91b224246c1886d1e8a23da44cc25d07b2092c767486d913223ec06b80cd0052006405081bb1f921c0c479886d044a051410681371b95360e46c89091ae3154c6ed4ceb89b61674379852a99d302940519145013e00b400c890292a335841a48d6c927b18bc14646cd8d9a1ffc27948a3814a028c330866b1146451445045498cda1522481c3f308cd238605280a30cd2197c46f914511c102562eb890306fe025244fc54d1b25207e4088756900337840e98d48812b027c050809512051ed60eb8e348f67092412788be8e4b029404f84bb08c91ba644f8951057e175a373c0a50142165c2bc45d7814637442eb81d303aa37922ebcdd1013e028c6a681d11b05152605280a30cc219ac49e44d989a213d2077c0a5014203ba26bc6c309e90d363d98800832f027c05180a11ad639dc16b8e7881df13742bd40959e6a0d2c6dd8e3503ae3582020c0d901ae3ce446c8e6700820e940148e690de605b438188a71212255419a81bb070a1f1440580950d861ba42b489730afe1c6c34c869112ee196c4bd40959e72399c46c80d7005205b438188a701b201041d28e6912aa06ec04a83a70142028c04f8d6f014a00646b888e905aa0afc6b590db12ed025679c88d901ae00a40b6870312120cd473388a701b201041d28e6912aa06ec1c287c50ef202540ec813302762524076c4db0aa213fa04acf3911b2035c014816d0e06242419a8e67114e036402083a51cd225540dd83850f861eb410481d7012a03b46e8409591b2035c014816d0e06229c0eb8f3912120cd473380d900820e94734895503760e143e187ad014602840cb809501da33a204ac0ef11b2229c0eb8f3912120cd40a78e6701ae00a406c8041074a39a44aa81bb070a1f0c3da834d0f5a1bcc0b6816f012a00640158039053601e439c83410676052c26d86db0bae207c26b84d90e49010601480d702da027c05180a10e06229c48483351e9639fc6b983850f861f143d687b51016010409980ed91d20b6c1a040418142242401480d702da05bc0a789031baa06748a78e8919d601041a686c30dba1b9c4c08e690e3e25542bf85688083027c0508d7301da01040518e7f01b600b4179829b045a01e439c873f206a200c13785ff0276152420e84111d093d2e0dd8f4a9e9b181436d4f4b9e8a255279ac09f014239946e781d71ad9399e1c488d91e7200a406b816d1e6a14442ab85170e3e399a79acf3911b20e246ed890907162604379871d1e6a25ec6bdc66711d113264bd895d01b6033404f80a1127e13246bd4f358d1625dc798c66111d1399e484838b130135ee25480a91af5374604f80a3014235bc73381d71ba124f649e9145127139a605280a109c6169c2be4de9814a028c3a249759bd225d433388e09bd3196c33088e292cf259c331865d12e9259e4b2865b12cd240e04f80a111ff240c47f4d8584423cf2481cf311bd207546c248ff9e6a39a246cc36d11b2029405186610cd623fc4814f49899611927a3c5810ad13d1605280a1217123fe8a288fe9e87075c0e88d7a9e7f029404f84649e7b16742e74f3b8d161b0279cc8ed01ae00a40b6870306da246a79acdd503ae35ca798c1d103a635426c7c1d51b1d1c0e37685570e053ca61838237050d3c9e80e81529e430c0411782a5050d3c6e5658abd07ae2aba78bc16509b613f4295852d091e3dda787c23d047e1b6a786c09b05d61d5a785c22f05520a1a784c475076e102c88484328e4b018c11487249e0f11e41db860108153bb630084089dd704743ee4ee79c1a113a771c09d08ee1f9a768c2f903e641aa0bfc17f02b13b1e2db858e9d7f1b943854ebd821e3aee0fc80e89d73043c0fd80e89d6f1afc24184c69d6b0bfc7ba4ead82120134819485590aa210a751c0691d45115622a84531aa50ff61fe84029d4f356c0bf8d429d4701b42974ea189221c6a74cc111020635622efc46f0836177c2044e1185da0bc47084e978a1a0f1c38d861708213a5620d84089d1b18841464e878c8e1a0a740c0a3061203a273ec6531f65046608c811d1a891f7603087dc9cf7016c01a46ad81aa034c38c86ac858b0bac11582d5058939be07380d51ca70a1c727c01d011d393635a831e87ef12241fb4e4383c641340ac4e3b86020aac1974e378096023a70ec5c11c2b207442d4e0d89c615da0a6c121038d051e0a6801b028d380e3ba88169bdf137427e43f7878610421f6c3ed003e0fda6edc6ed0e0537162c085c09b6f137427f4db589ba140a6ccc6df0bc610fc2ba8d990ca136ce33787089b630f942814daf82ca36ae37d85309b531bec1b04da389b614026ccc66f0afe1c226c9c4db09fd362e36f86fe9af310fc2bd4d698afe) (q (ReplayFast.packedGroup 6 0x37227d7c04f206d3eae3d383189cf3042c73c4dcb8c02372a671c06919c6105c20d8e589f3b13442794eff84523bfa7ccc5711fed3e160f180fb0fb93d2e7d1840a912322dc09d88909afb075c0e88d7c996701a4036852f01c203746db8cb30b653d260f881549e73037401181c69e6b1b542814f3189b6140a671c06900ce33742098ce29e3f008c00b814b0ab6050a77ac34b106912c639884b08347068c77a4f1d81ee0a6417687e70fba1ce400180789e3308b48314f1785e641b215ec29505793c1637d8f169e0300442054eff8522399a77ac4fb02893bce3ef90671f4241ac00481549dd71b54367852c9d8b190c32085e10bf93b0e17c90f49cdb351c0f18d429b13009c00b90d89aef35dc73681d51b1135de0eb81d11aed39563ae81529c93136c6d84d318dbe1c22687c43f0ca1339e1a582f91c8533060f48eea996b052c0d44cb38de63a12463c8c7198632c40e98cc0918f231c65a81d519cd231e0eb81d11965226e19f85f48f77004c002861c84d3376c2a782690046005c381814886cb376c2ab887884d309a47248ddb06ca009c00b87bb199e0fcc3198557118d1eee7248ddb0aae21ba134ce4906ca343c134889b06ca01b40358027002e106c2108f0107e617ec19f8ec484d300ec07c86fd00da01a40138017053601e439f87bb06f60d0c1a4826907e6226c20d84211cad343e687889b923e04ec44d4d0f9c920d94036806b00ce009c00b870310e6231c31c862d0c66218c44183f310fe0f646958d0f052e180468e86bb1a613926011801702de3f240a488c11161333e0368ccf0836108470f4ccf80da019c6678413199922c603480671ca909a631b8269116222ea4b7c7390fb2100a4acc36b11dd231e43c84ab111122c631988b10956231a134c6290c6639244ac84ab120a09a44b7440187661002755c6ed1d0939263148e489d130a4414a8d249d0b01b403484db0a59256647c826912b10d966ed806900ce0d940b7854f1182051472acdbd1caa061472fc179197d39560348dbd00ce336666c8175198505160118017028936f60c6818702fa36f2722c2752042056a460c0dd019e089244ec3a5075d0d9644e8701118214cc0358069004e005c2ab854f10f2223c43788730dca16fc40a8f610e1a1c241c4867506ca222443586390c66218c43f83f304d20f641a38e44913b155c441862d0c523a1242fc89d10bd23067e48557118139264778269125923064608e7f11fb23f41b5836910c523f643583731159230607080cf00d601a40338027002e18e431b84cb07e63a1473f88c119c6344c696834911de23c41ec88fc918301b4035806902fa397c7248e5b1cb2105c47788c10e323952742c8890cc621fa730c06b1cc20a8c1508ec09cc301ac0338d0d053a33e2460c06d00d2019c01380170692338c72d8e610536180446083f31cb2105c4588631125923063148637118139560358e55068e0d2477f4e5580d601a472483451ca939fe035806907360d7273cc2b7012539de00e82849cd31cfc3ef841b0806001c03d4e6785da418a720c17d227d38d6393826e9bab0ecc20a84029ba308a46e5c2fb04dd36ee87287f29b5b013c04847d78fae1faa6d3cf9d0821366e2f486589b0718547854d73861a43fa6b7c0d501a61c643584d61877a111a685c5a7074933be37a871c99d73fbc1424a538aca071208ec1e9023a056a4c0c06103e21d5a4bbc4e507961b6a4b9c5711ef92576179827492ab01641f849538ac606ec0e58cee92a307bc0ad494d886e0b7a40fc81f0d0125261f580570bf92446111891092830e6c108493f891a19241e58448927b084c29546178b3a060c108854d113e3cf467585cd20460d4426d852709fa3de430b86da92471f1440585689227112c2324911897a1742487c90f131a04e4529490f826a04ec4fa485f90be04ec439489d826a04e444e490d80d60a1c01580e892130cd40dd8fce92071a4447bc6f10e3523ce26d88ed8df61b6a46ec1650df6228a46cc6f507361c7a451c4e30aea0fdc298489583f23a0243ac43f08cd21b637d85268f6b16042b344c980aa02e21fac0a501463aaa04ac5f30c79010604a804112360db44764041812a35c448988f711da010406d80cd005a00647e48911121a23cc48783ef098a1ed204ac0951ae2025443688d911d2229c1fa88e90e4a22521fac04101b2035c052809f014600ac050893f0152132415f8977228a0fd44aa81bb12a2358414683470bd235cc32c869907490fd64b5893f01b2035c04f802d003203bc373894907ea0e944c083db0716369a264c04101b2035c04f80a3014235bc6b281bb068e25546cd86e70749025646c809511d2132433089768993236404a886d10ea228c077895511d2229c49f804101b2035c04f80a1015206ec6b084c9068e37a41d28d72914703bc4aa88e901b60334052809f0032028c0158f3112ee451432a896b08ca132c35e88a704c206ec127819690eb236404a88e910ea2256333897a90eb236404a887510da029404f889508c922663788ff4912b23a406c80a5014600ac35f86b90caa25dc15f8895127a0a1244ac9331292036c016801901462254317863512e610444b583f307b23c7c78c86011de9225606680190146233c04788950c4e25cc1348ef30546342a44ac8cf12662524474802d0032) (ReplayFast.packedGroup 6 0x19ac32e8b7ca43f16bc38d521d81fe1ad41789074a4370f6c1ec8bfca4332f141b58a12a39309348e44e1d9c3a1c3290bc6c30ad12dae5b5865b0cc219745b652159fa6124c86e519390124822622d1931889484e295852d091e16ca908c5431811483e18581bc89cb139436d51e189524782404c8090ff63e72906c70313c5482e2458448986f125c2bf85be969f30dc336865f169d30de61b8661167148262688568a40f007401983eea40b146c36d4f4789a23d1a8ffd1ff23ed480e29b853b0a7e2772634cc690cb619845a852018bce09542fe51ff8a7214f460c4c6186ea2aca605cc610a82302a8fecbbb0a6a2e728fdc36d1521408e1b68a949ef7408c7bd51f9975214ec5cb51f79412279429a89f8a3eb0db443551f3897e11928f8c06900ce06ba5e5c6df0dc61b845e54f5387120eba7a8c315075d19ce3398f629e9f136c8be4eaf9d5e3d442de8eb29d5f16e42db8eae9d633ac47a785bb1ea547be2f38240a3db0be415e490b86da242a8f5c90723d30dac44551e786da27328f2c3e523c70ef42244b7b96f6198432d8b8293870ddc4e14b439686197c330865b168947862528b3298f7478463d866116b9478632d866716b5477e62786610cb62e028eed1dd0cbe19845a351dd96fa19b462851db8cc2196c58951d986da2eca656c65b0cc22d9a655c23504b1313e655866716f92dee656866716fd2d0e5a18c4f0cda2dea64dc3bd08992d0e332866716852dae64d86670cc62daa64dcc9b0cd62dea8ebc20d03b10c8e19182b8a3ab093c1268a7ca3a71be42f586daa3a3041436051c78daa1b448e351cf86ee272a8e6c36d06ea2a5a8e5c4a50b7d47261278a7aa38f0a0c31251c581ca3fda8e1c37514e1470626e91c0a13b42742344c4d8dbe1b8462651c189fa36dc1de8954a37f154450851bd89ba016c02b8502a1ff43fc1674fc19f82362a8ddc36d178946e609c84f4a1ff179c87f51b78a6a0f6427951b58cf646ce3728708a3630db45844a8986ea2a228adc53322b546be00e8fcaa35b1bbc1af51ab8da21c7a8d4c6f906c5469e271886ca27f44fc1a051a587b213da8d1c3290d81468625d85d0a33f12ec2e6519d86560c8c074519b8dd61c6a8ccc0530171465e11085cea32b0db458251938cba464a8c8c033003e4642622cc450cd619a45a14c4596d619b462251938cc2197c59f519187960ef42fe863504b1463e1f785fca31b12042e8518b8cbe197462451899b5621b40b28560a30f1124889c481222546162408448a3070f0c2448448a3031b7c3728c96a2ff1ae438d50bba17614ba8bec6f30db5455606980d522a945ee37b8624a2f30db41ba8a9ca2eb0db48b9c375153543160528035028643128b7c5410a8a277a266c5c1099a1bfa8b6c36d178102be05785cea2d700bc7fb516586ea2b228aec02701c2113a8adc6f70a4d4566246830b22ab0b3c019844e983714dc29d8c1aa29314dc29d8c1495f30dd457c51438a6e14ec60b51418cea3ff20e7c1fd039d44fe36584f4a277044426551398a6a346c89751378dca19d4384513585f23902897c4d10f6944a627386daa23b139c0b48daaa22f03fc87047ad8f5a202288ac4b72227123436051098a6e13da4d1c37706ea268a87fc2310bf943de535813b18d943be1b68bb69c87018472150ed8cb63282875c5350a6e30824cac36d06ee0dd44ca50e784120eba872c0e3038d4376375871ea1b704ec86cc94706da23c286bccab0cc6327274bc5131d2d046e02d811a81e7081407940bb83d602ea82ac0f920a941e620b90789cd303e47344e418536390286ac0ff1c993b460318ed09d8f11c476345df81f2177a782c5511e0913c60f884f0812f03c404b50d185da4352399c0f90e65294e0f68a529ddb11f47764eb782263ada75ec3031d7936162aa8d84834b044c0d2419583de0652161c2f50585215e07d885690a711e4429485188ea2142427c1f3109d210617b8840907f019441f504d80b64132216c46d085940560d390289f9f080480a4f9984023e62659c89f1965185e37986169ae7080c6b94e3b821638ea746c30f1d1920f6085883c9d5718247e74e478a9e3aaa470c66d11c101260248e46839308040e44795860e1e52863c62f082143161de8502a183180471a50bb90da408a85cc39b19dd42de180828a8ea71d4c000800d07f942ce145830f06021b02855c22f0511429e1a48e72a14703dc71a5079876600fc14d834920f21ce43ec9035080a032413950a18db20d8a7ffc2a51ffd423e08380b6a10f0b5487b5081891a0c2c32686aa9c6b1eec71a507982fa01fa739c229052609b26c7c493040e1c642d9495d845a25726bec5a71c1932fe02b814a98d32d3c3338c68984f35f46c78e728317062c65f4c25984a43b46134c258cea19cc612507787b60f64556506d911e3ff444550618192031c82fcefd04d9414e11482f904d9413615985fb04620972824c4dd0aed410e100814c9ec71b7c7b18708885b0ed4229842ca08318340e04fbd846e3ef281dc2f9068a411a2b9c12f0ae63fda814c1090125406e0c680f500f1405624585710b6540362f6843d0ca13fd67fa8249049a28da7faca23049e28a2354c0a500d20d6c1a98fef0db60f2c01a46a78d4e039c3544fcf8d9e1b541568fef1f730c041434fb780aa02ca6e4ccd502fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff2960d1130d1a194295fc217257b0e641d752bb89c6366295cc4e70a594ad61b68a98a4d7016c6cf50a385da428a628c66918a1413e0fa80a10222413a88dc0ff2235437e02f90dea3eb18547bb51e9854e08bc142472986921ca288fc47b1ba942a62378dd49f3f04340338207223d3a8e051830701d1397623a83b7080508fe16882cd047e194272bc1271f3139460f8815a9c7304342e2923a9c17178c3294dbf80d6019c00b80251b7d370e34586529b7f0ca415c863504c1331e10486dc92bf03dc03e495b86d6241a480c47d0452161a47cc4290ca123d6035806906b923c61b6837710d522a6199838490b704ec45446ed86da23d21b2c6d101c201b4035806900ce005c01286ed0df60d9442d890706d20dac466888b0aa206c47518f9f1bde0eb415c85fb04c1216e1b286f70df60084034806706da0ddc480886b0aa206c475182090afe23bc36ec54121523f9a0a2c0670046005c0a2436586ca1b7442d86fb00d2019c0118017028a47d242dc3770dbb0d9437d86ed120e068c8f891e886cb1bcc37b86fb0dda1b740108023002e14cc1b2890712e2251c498885b02960dac445806b00d2019c0d488a5027636fc1a383a91c15216e483836b1116037c06e806d00d20d241a2885b074a394242dc94712fe01a40338023002e1804385885910b61fe440e8cb50412170c45284130abb04ec27b4365804214cc37b86fb06da0ddc480886b11de3f9c422884d0ff22074478806900ce008c00b814b112e06a409d82092212170c1e78cce828b052c0d740218aba23e4010895f028a0d944ad495f8aba23e401085330df605144ad806d00d601a41ae83631cfe0e2436c895f231224962bf885480431bec036806b00d2005c01080251dd614b436c926a86cb15441b248bb80d601a443cc6d70d9e0d8a397c3330e5d15760a2836d12b50d961bb88788347008c00b814a828b0d94134857f00d6019c0d18e471d46155c43c817502fa0514663436584d215fc036806b00d20d9495a88f886cb0d240d1c1a310f20d9445d80e1019e01b40348067004e005c31c8637257224942658e5b19be10842128e571cba15741f941a386ca22ec07080cf00da01a40338639124a132c95c8e5b19be10840c38425031a395c6e18e5d034638e295cc365117618e407080cf0996249431b8027002e338c72383f2a56f1a2c69c436586ea0dcc1b2895aa56b1bbc1b186d91b554ace18592b19e1e0b3a8acc6212421435617890d4a1a30d2486850cb8c9a4562838c2fd2195339e0318ce6a08b018482242c1858241c2779c0611de54abe1a29052a4d71bec92b836309ca49aa956c6011e0e419413945878c02161c6e552ab884200fc03d4e698f1e1cfc03c800504dd0ff60bb8e6908363e8441b801100060ff2954c09919814a9e375871b06224372352c6f10d4a1c72952cfcd0d814a8e2d185d0a543044484c529f84464a6a668c69519a11dde268813709ea1ddc7f2529d860a3ae294dc39f073a03a28a4c55b232d316e2cb85d0980b164c8a48c050a82316a42ac8551b154a661bb837513394a5e2c08fdaa52b194c3ca8624a527027c0528466a5230fdc0d08460a51f05a48a3c52d1e6e14aa47dc0a1014a035c8a388fa82bb05741b1528d8db236a2945c6d10da604c243ecd9f0af521c643e85410a8a21c243ec87d0a8e24a2944c6d70d9e0d82943c61f0db547f600b802707dd47e68fc91fca31f462436c9268a25f179c8c744e58df61392404c809225d49d612c822f1fd145ae347927d0d8144a62c98e0c9e2b1a243294ed58dee44a26d2d16b0599367e05292749b2f365c78a8da505b63b7a6cbcd9705aa0b846cf4d979b2e0b5c76a5285a48a23b2941c2ff05a123b627188eca5034644227527fa322112293ec2ff060a194a6e4c2ff059933966e4818702ea339293dc1fd024e05b293cc4c50d8149de0ff8ff68e9b00bc3a65275877a00d2939c3bd2226111a938c44d0bca0ef42fe518f803a00cc8c7526f82aa00243f3526d86ea0ddc4d452618792111a8fcd1f90a824982935c069006948e63868fdb247149a60b28fe91b52499e1868286a4cb0c443584f37891e1042799c5e31a72195c118924e932f0dfc4cb4d239a463ccc20b8f36a4c7482c2bd526197262e5c29b8b9ca4bf2ae457284a51589497637c92450db5496e1dd8da6a4b30b4c9278d38a4af0d8c09586daa4ab2b447ce8adaa4a7141c2878234a4a31bec894524f8cae1a3c1664b27965614dc5935245866e4912926d2470d813f8688e8fe111e5492e59a8b690a6a2d4a924c5170a161b6a0afc15f0351491e06980d50d61491619c8034a47712142625211861e0a1a600d21113b6151460052118a7e14dc4ee4f1d80c63c728ffc4a50b8547de8ff91f72422317a60dc6fb09ce0ce436d4c0ba476306c605524382ca0d72920c86d247f1bec36c835ea47b36bc2b051fda3fa2eba91dcc3318de14d464a52398dca2f225e5cbcb0dfd1d4e0328752a46f05ac6d541258246049436d4e59845a02ea225c4e9089110d6232844b086a3e6a66ece5919ba106c72b523586d248ce1b589a6a4631b7c3718bd2a45f093c5bb522d849e0934543522b87b60f645ff44bd897a12d407451cf86da473a914c36d1761489e1ef85028ad31b2c2b4522586da2a82911c40f0c493fa637d8fe8a443) (ReplayFast.packedGroup 6 0x3be405286b91db54ed623a846f1aae35640528f9ea767116c6a953b18ae23eca9d7c2ed20c63bfc1168d490fb635329d6c68108a2191422453ab83e607ac6ae85711a894ea66a193a78a4235729d2c12719d943468688d42a1eb350c75390f49caf078c0f08e56a7470ea46a881eb03de395e6a28e571a85438610e816c82370ecc6a9800d07620bc435a80ff08de01943ac875721c21f4486184510cbe1a043008d4b023635249d0c2c5273f1e546a6539d853e3522153c2a722594e6e6a7915185e203fc147841b2182352c35a82a91a9200f48a8807ca7330bc435a828f01fe0abc15a8d4b1a9218046e890830f460c7a1ffc20307fe05b4288801b1ab6106420e8d591ede32c21ffc099040601a49cb8cb1033e066c6ad8d47083210540f08d591aa604343c48ff9090a05c47408d49051e0abc6a78d4d05aa352c17680fb217e3c5c1ff879ea72f1074901c5111ab547de7c390e985263522415c2fd08e6104429085150bfe35746ad870703e61a14763880f1055431e084819b012640dc00c801b003e453c0fb85151ab6368c2908d5d0a3a01b487491f701d2431c20851f79aa6103c241846308ae356420f8bf8a1d307dc28a8d5b0a42357428e806d09120fdc07490c78c6230042da90c70e0e35441a88610a18f163c0f983971aa13d6630083b308fa102a7a6c521218e3574265847f0e0e07cc874460b8c163d326a0c0e919a202b424286c09a5f3504697841b1eb1350620984171a8130068fb89f39802480c2a3854113e54e564dc93938cda27aa9c8c66b1c7f19a45a44d678cd226c2289c5130a121b6a6b1c5190a3e3fba16dcd6305b60b546b34d639ac60b5c71f4cb7996e384c6a682e11bf132de6bf8cb71a9e03dc973538f8a4a1b6a9c6d2451b514e2e0b586fb0a5528d69c58135027228d29c5c9b302762612716c4551c45115e22c8e2d08ae356222cc45908a6355a6ddc0f91b764b3a9c4c17702b138de71b81aca70f078c0ac538588de16f420c84b2a707007c208538188fe1f9a028c05102954dfe22992cf0c8e1fc43f4842ea6fb0a6c040405980b2052a967c453259d40b609d89829d0f013c0474e6388fe40fa6f9c2f71d0d37963ee8ef30022100a688c4d11a22159a6f0c5b311f603a26dec669164933666de8e5f19b1376611083ae9b83134409b84f4984f309c6f94db3918a4dbc45f43f587ea259a6cdc3e5252533263728db291f7036c47d45d78146175c6644d7f85b60b5c6fd4861814a028c6cd45d78146175c6f28dc102ee2182400c8011b9906e66bf8e6303aa37820dbc1b7037240b26c0c1d51b0135de00c802b04b132ee6bb8dd8997332e465bd37d196e0b5465d537d85ae0b6c67e537b819a1dba68cc5ff081533ee46288ab057e22ba65cccb919f60b8468c537989c615f29bbc3f7034211929bac03300620cea79ac3e51e6a34fa9b9c03109d24dc62bd92eb0ae94dbe05180a522894db62d390f2a6d73ca47558652a6d30d2488853678b76079c10a5365887219429b1c48d0ae947568ea8b6304922b729b0c37515214d7e1ba89989e7b0dd44d0498786da261a250c2110306128479e839d073e4a829aec73900f14d6e10c859f0b9d4d6609d8a4ca6af16bc05650eb98ca43ac64353538a764d4a9aacc1321d6300a9a9c54118b14d4625f83ec94af04e452b500981fe40229a7c6f906cd4d362f48652a69717a49a4c6990ca54d1e3129343069e1b6a9a2c57d042614c29a1c30d19d54d061e4856d089d4cfe26e84ff208715ec8218574a67b014405c533b8d3242e299cc3e509f94a76249929ca66f1bcc2d8871ea66b138c9305333a5f20a7c8675331a57e0e6c67783af043a3342997c4db265b1bec0b2852c8faf160469843dd876a10bc3eb83dc9a53136c694532b913e1534994c05909f94c9e1c5833507054c9619582871e2b17a478a53238d764202990c4bb08c14c7e344849aa63b028c18592a09adb075c0e88d6ca6370be413950c188fa430298cc1e501fa1d6290bc6a70d56124c38f4e6b86160b3a384c5811ec2201490b87089b0f4a6c38f4d759aea07540e88d869aeb35d40eb8e6a9bb337646aa4dcf9b9e352a98bc2ab25d137ce6ad8ddf03a637ca6f1cdd703a637aa6eccded03a637626e7cdcf03a6378a98acd531a96355423e8229076610542c35313849a0924586531192d6093c474492f8c8e24ba987c0e900560a1297cc03d25f14c3601e807aa6170a6473443ff80ca0ffc3f35309805e3ed2983c6bf0ba94c162f1930485971a741658652a60b49f489053039e1e0b32980c48b1ac14bfe307828687830f041f852cd8bf64b3297ecf0f1f69433e8678318a5f7412c0ca52f9853e01e297bc78304294bd61c490e6a5e7199c3318b2ca5e3034407284c6a5df156c0d951e38902478a972c1c700364b92976c33507094bae10081c69cbf06141048dbd1cbd4ba61aa83aea0130bc480490d4a5cf353c6a483fb1a994b9601883f0a223078c8888152a017026c17582d520154b8e175831ea5c308a41374eb1821a024a757ceaf1d614b7e8a7801b21354b7611b830705094b6e3b5840525b300340099062a5af3aac79085fc9d07106474152d58b2e15da969c30f05154b460b281b0a59f11b425752cd80b60982965c53b16494b262458446a58f09fc1ae52c582ca06ba961c6530cde)) (q (ReplayFast.packedGroup 6 0xa1c146828f068601e439c875d02b150460878d47021632c40898d5901d60ff2a07c03301aa1042a06c46f08e235546b18d5ca817078c1798e40a64b05bc0bb92e382da350a886c2eb05aa4cca1cac1f103da079c6a18d451a8e0e5484d8cb09adf0c34017812d1ade1b6c92886f7051935be08b8031005e053c0ff80a1061a01ac3678619050e0a3414783432816353488681570eca1e9c0e0911d1df2405c6b780eb0d664c949718d4ea21b350c0c0817902fa356c6a38cb11d0604248868530a81707fc1a7830d046e0b3c32588ed24a23fdaa04c75d28060d0c1aa8d4302fa0562a01c60f0ec1455608e8d429f0311c47c0451f80da147a7e8ce411a95147e0e4848f040e3a04a018d570ae2455428f8ff70c9e3f42a01c48f040e3a04a0194078a1a356aa02c645059d500e075806108da02743aa878302f616f410a5401a02a354c23184551ab64ffe20f8aaca14f0bec9ff8789214e35229ffc78f1f420d240ac53fd801e09ba874c28f021a3c9487453fb809a43a2937c7f30fde412c93753f9851e415c0478d49003e4fdc1498d4aa7ef18547378410a7eb17fc35d86aea7e7019c08580e8a7970d0c1aa93cb1a854fc620d841d1ab217146ad53ef8fce002c13653ed80b644b62fd912ca7d7079417787e6a7d3079404d82f50eaa1f3481c93e7838e35129f2c64d059d4e9635c8114a407026c17a906aa21719149734f9985da0bcc6a7910b1a9939ee7cc8d44877f0efc73d515180d64be403c8d49006e08bc01f8035077e354a7dcc19324053a0e0d3810922990a9e032846d013a03f4741841308324f5c6a98d5b1aba013c0b88d4f27c23e0c83587e720ce420c3be879f22a24f7c255831f052e0a746a58d490bf60a9a7c1c1e327493a0e07e83b700ca11b404e80671d06353c9f093e30fd61fcc83581e503ce078c0f08d511aba350c6a28f83270a480a7c1c0a108da1acc35a8d5f1df21ab432284330ac6073a741c0fd08da05c422a8e791f72078c6a1819f1ab63e0c74152cf86aa352a7dcc1711aa6042c15b80fd076e0194236809d1f72101483387f320d64b3c17486b3065d3ee624b842902e2118c22a810b056e17fc82b808f155a352400e82931f72352a9f1d0671cb94546236809d0f3e422c6a4850d1aaa45446d68d53082639728a8d3e1051e0abc8a88d4b1abe4abc77f831f1aa217fc3599016a7af02742098d5302e2353c9f093991a8e03f4237806503ce16ec3ab87e720261df49eb93df01aa3eba9f0c2e905d60bb41788d4d1a96357c11b82af25fd4f5e9cc8d470b76079c04e84131aa605c46a7804f01fa11bc032877d0f3e4f7c048908b051e0abc8a88d491a96357c11492af05da399c18f8d510eaa17fc3599153101e1c142c74291852208a4176846f00ca03fc06a8493091a35746ab809d27ae351c0f385bb0fce41ac3be90671cba104c6a98faf27bf05bc10a53dd833e356a9ebc09d08de01949cc8e5d0fc2419c809906b04da07c40f683431a860e546a2509ba732353c07f829f007a01f439c87d92136352c9dc93d6a1374e646a780ff053e00f403e87410f4e1ce43ec909b0bfe4ed49ebcd5f091a39746ab53b59a9e0a7c07f82f127361ad4794831d21530b546a6509ba1c6355c24693cd1abd418672780d500661854208502988f64ed46ae4f019c22352c08490151d0e356c6a982ed03020a5c1a48f011a921e246ac90a90fbe1f847d0901302ae003c1364f01869206041148e7320c21e4c3f18dd49c2311646af810900ce0fe4187860f055e0a1c1459015003a00ac19b9033213614bc77c8d3a88b319bc7088d432052353c9eb816f1e02352c157866f1c22350c8148d4f27ae05bc7808d4b034e356c23e81091d0e354c20a8dd50fbe419c7d087f308b20d0c1a38d51061a39da22cc06702ae056408c81df03de07c40508d511aba0c347cf80e91ab2122c22c911a9e030bc423e93c30c020d24139878f0f263e843f18f0102ad40a623e8171056e354c80a8d5b1baa1f7c3f08fa1202640a40b793dd1a960bec300834904ea003c0ab53dd82124f741a191aea7bb05640f793d2a0530adc81453d782124f5c7b7903322a235629ebc1091f5e354c0268d4920ca352c1578092a0cb0a447ac86010fc2404c6e84e119abe04240cd8faf1aa64f5c6ac87891ede3524049801b056e0abc8a78d4f1a9638441a18f5920ca39ca9ebc19b27ae4f6e73c8d4ea7b343ec6a591f726294f5e6af847d0212066c7d78d5307664e6420190670fe607dc35a80ff096616d411253d581f201f29e9c3ab1aa13e0e7c18e5ca733106c20c84131962356c3b18d52a2a34e648a88cb0a7a319347de53cf85aa0a4418e53cd883611f42044e779cee023a8d7c2ab235e023a9e5c179203115ce1a183990756351c2b981e302f204640a953c9876a3a1c6a94f1981363c629d2c5111a854d760c68e411a864d741a28d51278e02649d28d44a78f1f9c8318739000a406a9e2c09b013a35346ab84811d014d761399047206a00049ae53c385220a646a48cb127834eec3c48d58a7770a5c9dd93bd277f1e8c86a53bd8c0211f48339083080a004c6e553bba77232c415a804d05f6180420c80911ab6067c6a1834921aa3eb413953b981fe0bec14c93b7883643028f1c45b23c520b614882d510593b6e103848500ce043474083110e32) (q (ReplayFast.packedGroup 6 0x10143ef8fa10ae5083e0cd8d4702f2078c03283470b06356423780fd1c76352c107828f053a353c0b8810b0602023c6a9801d0766104c14385ff0c1e10146af87df0fc60bf47d089812631083e032819b1a8e078c0bc846f01fa38ec6a583471d063ab43b2904b0f9e1ef43c0920306f608541078d4d0b7608dc1c680990eaa0bbc17e8d4f1abe0aac1c7c60f24210e360ed87731ec21efc3ea838d071e0bf46984ead83364e1c6a34e838336351c0bc81e31ded38ee1a3822905260be41368e118f1e420c7d0906b130300240a94583868e066c6a3817903c611646a5822905260be482f445983360e241d7831b8d7e38ea132c2ab075d094e1a38d42834f0eac921419b8212066c6aa845904a6357c6a8831b1a9e0adc791419b8212066c6a582af27ee007c047419b8212415c6a485831aa209941478345255e1e3c7d081a71abe410400f90371f22066c6ad89811a85069e08490571a92099414785831aa24abc3c78fa1056e353c1a28e111a86069c4c08d5a9c23042482b8d4904ca0a3c2c18d51255e420c3d182b71a9e43546ac84830f1e203c0cd9037003e3d324c0cd51030207bc0ac42658b0635441328109202a3a1c049808f1ab6354c0b7819b003e4fec6a1835d20820d2c0f78d5f151a107c8538d58863711647088d5f1a9626046ad831b1d0611ec2378d5d1ab21ae47b24e8382123a1c6a98e111a964f846ea8f010fc2350c8098e8293030c6c80a425388b2357c4c08d4b1d5a0ad415b8d491a9e094c24382911ab13ab622c8d5f062240a44c08d4b021240547438d5b1aa637543f090130756353c1768f011a863a0e96f819b06863ab473ece731a912606084898118170abc0474981855e007418682870c2a183c6aa84591abd1f2e8b881588b07160c129479187ee355a33bc4110776354a0d3c1ef05de069c65880f71c8205f41518d4b20b21f3c3d38393063e1c1435987951a9a026c82d846b0cee357c18786210d5d069e0f78109034e3a0c81b8d5d003e26043e587909303412c0f7811d02b225446a2816f02f205f408b8d4719623a0c0848d5d20e6024c6a4828f13021f2c8419053055e352a4c0c17d196205e46a3810902de024c81b801f003a07d40f7814f07121e446a782ab1a960d7417c83930e0e357c7fb833b0382138c1e9479185de0e4c3838787a082357a3b1cf751a910c6e08490571a920a3c95790830f461e3c7d0878b20de0adc6a7834505f211646af831b1a9a1d8c0fa81f722aa35123b1c30b01460424033931d1ab20a44074431b8212415c6a482d5058a196c18d42538212415c6a4822904ca019c0fc88951a9a0bcc129828f0f2209b43c78fa10ec6355422c8d5f062203a405080190082351481b816522a91d8e0338109112a353482b8d4904a60adc6a782f304520a3c13281f90f2209b43c5906f058a19143c7880f1cfa357c3238d57014a0fdc1e18fb301d218c4315867d0f0e1d8c0278db707e51e1e7d984e30ac60fdc2ff83c31abe431c7988d43181635149d88d5d0a5207c40d385610b6a162a129c067021222546a682f320ae35241148093202a3a1c047819b1aa6006401b8d431d7a0d241498d4f04da0b543c58a750f0e094c6d183d914f1160e2c18d4b055e185473745838912355c2418d59091e11ac033810903f239f46af85831a9e20f40b882b727f650022c1c2fb0212415c6a4822904ca018c6ab809d1aba356414b80ff0d6a26046a984550f2209b43c5879321061fa43fa906b085a160c7ca49819a9208a413281091f5e066c3c88d4304da404c4c04e7d86224104248802d01d11e461a181091a960d246a1914f03361e42415d3b3098d12c66af86b508e603fc2ff82e901ce20ac6a1806103de3e246a583070c36353478688110d021a1432387071aae357473e850d09613e260f7806106963914835907d2106003c13a4e458012002c7224e678d6a03fc174830d0612352c6a693bb2786352478b8fad279d20ae206882a903f026c1168eff1cce352414782991e4a32c2258c40d057619f46af85ff01360ba406985210b2615c46a18d4500c207a46028d4f096248ec9058d590c8a1ad407f881e896317fc2b88d45180a353c0f481191b6e158c6ad809b05d2034c22884b11ab23e243168c0102de3e140aa8d470ebe40c40e2837f07523542602c2e906020c0c6a58d51045a0d2c60544b183d2018435a80ff180a12c42a192a8981709d4810811c980b1ad488b467d9abe034c239847d08fe11e46ac8d551aba355c2868d5b269a14347d98d930b26169c7c4862d181619f46028c2b191e14d4635482d9a8607c46ae81e91a8a17fc1168d5b283235441818d4f0622357c37b80e701be0364296840d261a4ec46ab8647105a352411a8035025a1842a0cc2e901a607bc1a582750f1e3e840ac817f02de40dc658530d85761a749a652e18bfe356c174804f00b632c46a48ea701f210949868739206a50646a683071a960a5497054199a9217fca078d4b060209f46a7941785aa0a7c53a54158d661ad42658d58a827078c0f294119a860d546a8540f84560bcc14a826ea817044c6ac846f08e24e9c6aa5389821632c401e810f1a8e044c6ac80eb01a6078c0bb940b1a96503ca068287051a0a3c1a18079203a4e22a07c0eb021632c40878d472816352c0bb81e3007a034ca088d55281e) (ReplayFast.packedGroup 6 0x202843c1f90406351c0bb8d42a0c34f946ab499788ee1e4203ac99700ea351c0cd81f722e232c203ac99700ea08248308cb1055605e46a18203075d41860c6899780ea265c3094f9581ca03442654f2781f603dc729cd47033632c24cbce53132e1d7403a8f271aa20aa4658817f1a913c9e0ef820303fe3c9c6a149978e72265c7298cb09d6b0bac16a90be9ca70abc03a499780ea0ab41548d4f1a9203dc97c4613855a353a2b9cd531ef2355222cc1f703ea350c80c8d4484f307e410181ff1a8e3e546a1417f81ee0bbc0b3d33305aa4e7a03ac17f00ea32c4309816101a2024a03ac17f03ee351c0c6816702fe07dc6a380f500be08146ae82031aa201d40ef80d101c601e43a0907f0f4e09e414292dd045e35346a490872406353c23f8471065e357c35e8d5884f305ac0bf416782fe038c06e80d7007a00fc6a48d53045e0a1c14286f906a6059c1df417f80ea350c4cb8d5f08b209e40bf445981a215cc30989971abe350c06880e31d6a355422c85ff1ca53ad6071906106371854143417f9a8601d40ef80e319624b7c18d80f51d6a356c0bf8fa10e7e020403c841d007a3554863cd831a91265e4cb92fea0e305f4658499781a200740478d43196241c46588d43041205dc75a81ab132d41c60be831b9a8e07e46a881fb1aba07d46a280e320e20a1497f83431abe406418d8764a0e3351c0fc8d5103ea04646a28227045e08dc6a48d4d05ba0b0c97d87989d6b32c403a80f502ee3ad46af92ff045e08dc6a48d4d007a01e439c87410eba1e9c83890c71aa141c60ef81ff1e4f04640aa4eb5996205dc07a807503be449c13c8f270002000c01e90451a920bc417b8d4f1d6a3532793c17700ea09e407a81df20e201e40048f26a0e34b7c02f807503be03d413c882f200e351417e81ff1aa139de01e8d488d0b06b4049461381a2038c73b407583be0344071828f0c26350c101820503ee35446ae8d470d0a01d4838828b050a0074819819f1ab64c742dc8d5f08fe1c1c74386151aa6447c6aa5071851e1a1403a86131a8603440b09033009a352414e81c91a9d1a1614780d102de1a146589033009a352414e93da8d0b4554309c28f0d0a184c658817d00e91a1614780d101c60a1400e868502de40cc96f8cb08d0b0a3c0718285003a034404780748c27184c2ff828f01a2183c30a8d5f1aaa11642b9c16f0125116623e80d11d0e354c1a1819b1a8e1a146ac857308b23542342c47d076603f42099071080a35443ef81ff040e3e8408c8e511ab9184e14780d101c6394a18bc47d1abd01d60718cb100ea3c2c79640759962017c0ef80d101c617fc30786150c26357c6aa847d00ea350c10181fd040a07dc6a88d451aba351c17e8707013203d420087510eae354c83788110d0a1acc9b3828525ba089c6a682c3062e0cbc6a7536781ba035c14182a106a6059c1df8d4880eb183c6af86151aaa11f465880751962038c142822f1e5901d66aa8d5f0bfe077c1a181590ece1f8c204840b00ea0034008904505fa0e646a852ff81c64bfa4cbccb103be08bc6a4803d26ce265c6a881f9040607fc6a38d43023203d403c901d02a9265e658822f26ce08dc6a693871a8e07d44cb8d44a70f08dc6a68cb1045e4d9c6a4803d01ea01e43a087a7218f421c86353679a920a7c863d0c71a9d4c76071931d02c2183c145531d81a2038c819801d25fd4c660fb81911a8d447e88f858f261b203c3ef52df831a351c0fb917182fa350a8aacd4303ee453e0c68d46a24f11f423f91179aaa14346ae4e4f8e721d740ca427986860344071828525ba0a2c1178d4d1a92026c17b91171c9e09e46585117868e3542863c0d11e4541c60ef82fd08fa417e7798e43013600346a6840b0bfe3ca27d6c05b0bf6097a7cac1891a89398e1048fff075d393e0fc82071a8e398c6ae427984f2393a7c8c08f19613d9617b8d5f05d6353c307938886371f3c83841c983920c6c6ac41c982e2354c1ad83531d561b6c0cd8d4706aa3544a09834301fa3d9430a81c9082635527b2c2ab0602449c14341c98bfe18543078d551abe019423783b305fa10143ef90670f9a41ac1c980990e0e35140e48d5c9e973c84796c2a11a910b9608782e49e0303e47a5473b851e125c15782ad0552183c6588d4f0e76352401e8f011aaa106c9ea87390e7e42343c18f2d2136124c6a38d5d1e9706349b34f2d9a9e0c3c355864527413c0601e860f092e12447bb8f011aa6191421093d50e7242343e982c51a9a42046ab84571e1b11b41da842e9e030c3c24886aa9def083c6a8846f1d06352c18685ff1dee0abc7294ef78bfe3a0c6a5819b1a8e03f40f180650216353c8058d4d1d5b0abc7944e838336351c07e817900ce3ab42ff86011abe0a9c6ab8ef70216353c1768e831ce53bde24680a5062203a40ff8d4501323cb46608d4d05da4c8c6a74ead845209c4741ce830f1d26062c1820f1aa2066c6a3817903c626046a58efd045204340338dcb1ce640ac1388d5f05d20bb46a684871a9e3a041cf93f49303066c6a38179055e15ce186810d0336351c0f18ff9011e15cc6a94583841e35440cd8d4702f2078c1478293053a352c6a78171061a042c8d7808f1aa640a41a18573803a0ecc14385ff1e9605621c6ceab06ae0d3c36d81711aa60ecc18690290336351c15384131aae)))) (q (q (ReplayFast.packedGroup 6 0xf0c1028f6f03fa14840d64205803e20f46a793e10336351c07d83c31aae02741dd8d5300623564231845708da14346ad85bd083e12b448e87f10fde1fa43f393eb085a07846a8856324ee35120fec4671c71077e79b81df03eb18546a541df891e14846a185191e6e17fc0cd8d4700ce01d40ef8d5903fa03e4303860d0c22357c17d92a91f1207d46a28d51051e4fec050812d011e49747fb80d31a1507d679b85ff0a42350c0f181f51aa203e478c92a91a9a147c6a241fd83be3564239878683eb0d2c77e931a83bf1484061878682c7404c4ae40c38336351c6a181e3214d01d60ef80751a9611646ac80f902c6099c658819b1a8e030c6ae8205040e08046a18d511a8a046417c834b013207d4822849f222107d60618d5d040a350c1338cb10336351c0fa8d5502f6501a061c267196211646ac80f903ea355403a8d4b03be0394068847103fa05bc83990371a92007c20885ff01863bfc9ed41fd88b235641338cb10336351c2dd847101f201d46a5806303be09c46a1820303fa35446a282f901324092138c4591ab211c41338cb10336351c07c81f51aaa01d46a5827103fe354417c834b04f217fc1fb8d57013a390a138c0751a96099c65883c505da353c7c38d490452351422c8d590336351c2dd847103ea35540ef834922d20a4c3b287672026204c13885ff07ee355c2b2858a878b351404c811908b2356423880f900ea352c0ef83492089099e0b184591ab203e40fa8d5500ea352c07284250842356c6a98f770a1a17fc30685151aba357c6a1905325be0bec7c492a91aa207fc6a2416388b235640b184711aba07d46aa940700ea352c22c8d5902c611c46ae82071aa208146a1834b03f6351c100811901f216f40bd911082c711646ac80f904ce351c0b18d510406350c0bc82071aba16ec0ff811900ea4da46a5416388b2356407c81630186099c6a381f51aaa01d46a5806303be0be43aa878304f2350c1028d5d0b76085428a93191ab509e603a8d4b08b2356407c82f91f11030e22c8d5901f201d46a58099018635140fe81ff1a863e246a8426b8a2a350a133c4591ab203e403a8d4b03be066c0fb81f91962350c89a8d5081f303e407e8e5282c717fc1338cb10336351c0fa8d5508b2356403a8d4b01ca034420883f7003e0eec1e28d5708c640dc04e845502de058c6a18ce71aa207fc1038d450afa35742b28bf484cf17fc0fa8d5500ea352c0ef80e504ce10441fb83bb1aae354c04e803f0536437a133c0751a960be413582671aa2421c85f827883eb01d46a581f51a86080c6a882f908b235640fb8d4701fa39f4658841b08de3a0c300858d1abd3a0e14d8e348b1b11646ac81f51a8607dc6a380fd08de07f46a2809903be01d46a580630406354417c87e70fde08146ae85bb1cfa32c420d84ad08a23e043598755101e039407185ff0d5e1c1486e858d0c82158c2b2828f1aae437c6b0803f1aa539f603a8d4b00c611646ac81f51a8607dc6a380fd08de07f46a2809903be080c6a882f920d6419c0688e7d033e40dc0278d531b43104c6d04e7d88b235640fa8d4303ee351c1028d5d0b76356c2e98e7d0832058c4ee4e7d9ab607d498c8d4283eb11646ac81f51a8e03f42378e7d1aa207fc6a28e8302f24aa2741c0751a960bb46a78e7d1aa211646ac81f51a8e11bc07e83fd196201d46a58f871a920a4c1a48e829cfb11646ac81f51a8e11bc07e83fd1962034482b820f1a9107d622c8d5908de01d46a5819b03ea07e46588d451aa203e44244e199f0e352242bd2f70f1d116622c8cb10336351c03a8d4b1c32353c17680fb10ad386606880e3056e432242bc45919621e246a4819b1a8e01d46a5885702f2350c10181fd040a3d246a88d451aba420c04c90531da1215e03a8d4b203e35748298e19013200246a281fd03fe350c6a88857069639f280fd01f040a350a80fc2011a8a081c6a880751a960d2c80f8e7da04239f2829c47b20a6355273ec0751a96116465887891cf9386622c8cb10f12352403a8d4b00c6077c3aa87571f42404c7a48e191a853d2603a8d4b040635441a28e729c33116465887891a9201d46a5806303be215c08c81ff1c76354242bc0751a96077c70c445980ea352c22c8d51040607fc8438d431a8a215c7d0916890af11646a882071aba421c0ff81f91a8e03d442b8d5520a6351404c80751a96018c0ef873f21a635247a48754a0a711fc23b89979abe265c6ab4f4980ea352c07182ed22e1215e22c8d5103fe351404c81f91a8e03d41038d5d0406350c08c908700ea352c0ef80e308f63d2478e8fa11a9e1cfc86981a51a91116603a8d4b03be039406882f908b2350c0fe820503ee35146ae8d47013203d482988571a9e1afc8aa877d042a16d4265515580ea352c03181df1dc61f9c6ab847f08f6357c6aa89978786410242bd05308b2350c0fb8d4701ea07f46a28099040a357403a8d4b03be03940688299132e08542da84cb00ea352c17c806303be1acc35c88571abe4e043cf4997a0a611646a181f71a8e03d40fe8d45013208146ae80751a960be403181df0efa1e0c3f38e6908f617fc4cb8d54a0a7455422cd2df00ea352c1a582f903be414c22c8d4701ea3902829c0751a961d94809829b00ea352c1a581df01c63b0c82980f71a9245c60d28d4ea23f1af426550bfa03a) (q (ReplayFast.packedGroup 6 0x2fa60938d4503d600c429085151aba356c3838ec7034235623a8cf871961097637b85ff1abe049c6a281eb07120bd46a58063013204ac09480bf022e00c400d802f0db617a42f082cf1a9a08b41bf875105860b243238d570f361d5478c903d051e071412e85631a923e6c1258d5d0e461c1c5f4479b8252049c23f847d1aba3eec6aa4751813202fc08b879b20de40f43a881c508fa11e42b18d551f66355a807c7570f9e40e276dc2af1962188e156939a85eb05a417a461b8c36188c36d4c0fa80a10ca17ac12b025200bc17a828c8c330aa46a442f58dee182436d40bf85d23b6c6af802f181e02fc307828c817f3b6c6af8c0f067202fc30c9250817f0ce41a18edb1abe0bd460780bf05d200bc143828f055a353c17582ef1a9a3544325835506ae1b6c6a1812f1a8a403c1578cb0a01f05f44178fa3807a3e067858d489db70bd460782e9005e19bc1788d4f1db6126c773c2ad050d3b6e1788d4f181e0ba40178edb055a0a12746c02f1d1a192460d4edb85ea0bdc6a6864f18350d6e0118029021a448a17acc0f05ea357c17b8fbd1a990bd660782e9022e00bc77384870922124c2468d591aaa35746ab82f5051a0d0c6b9835b1a8639447d18e5c86b700bc60782e905ea0a34095835b06aa35449598eda9ae7106c9eb8cb085eb3b9c35185ff091a355c2498d5d0922355460782e9022e00bc03a82cf1a9a0bd46a883a51ae60d0c2788d429dcf303c1748023005200bc03a80e9059e35341758d4f0c1e0cae355832b050d30b630c9286981f352c17c8d5105e64c246a64c0b891a19247734731a10235322c4cd631aba08e411d85131ab608dc019801d0822357c6a682f7013603e406a84891aae19643238589181632c22c4c5b708e6017c2128c15030604046128c2d181e12cc2c487309edf0cdc8e391d29ed3018403192cf1a853d2e239847d08f235646aa8d57014a20ea7a4cd4701d6353c0bb81e306860c3c03a8efd02a63e8439f92f91a92183c7854efd822e071c08c4edb85ea3532768c1ef20fe018407c92031a9a1ce43ec800900221f9c17c82ef1a96353c7688cb11db60ab47944edb8bfe18844188d549da30aac3078f289d5b03e403d841b084a35546ad8eab0a2539f60f7806101f200040038003007a054c6a4876720963c843f185ff106235543108d5f1ca711cc17e906a9c73018c04d80f905360d1481590831da2480c6ae81ef1a8614447dc91611ab5342e17f81a492bf0a644af4981892201d418293f3003220f2395cd4b045235546e587932106404c3f1847d05f618040b780630336351c7ac840b0812354c006804f0e5635740fe8d5901f210643ab8f831ab51cae0cd8d4703ce41ac07580fb011e0adc6a741c98336351c08982b7012605bc0fe8d5d03ce01d4033937b19ce357c23f808f02e2354c3c48d490d7e17fc0e48d4b04520bec4c08d5510763da49fd83030b6a09bc6a8878f0e0e1caa4c0d0e91b961e4c3f18f58839301d40338113056e4dec6738d5f012605bc0fe8d5d08fe023c00f87891a9246bc9fb8343039235544c08d4299cf0c1484c491d81ea063c03d48578f2640d43f18739080a001c03f47f188fa019417b809b0fe207cc409c51f1aa11fc620d80f908fa019417b809b0fce1ce43f888130c02352c7908d49007a3d2c03e481381360bdc23e806501f21d643f18e948fe3019407c87590fc6106c2c6c5ff0811162e07c8065033605c46a38d5303ce104c834451f81f20eac6a381e7204e3c02216c42d1a96116618082ad065d10b62168cb10bfe11bc07c806500ea18046af8493060a1aac80b86451aa2116488380e91a9a028411680bb1a89116617c80691a8607bc720442d80ea066c15b8d4726f60a9c6ab848b21f64fcc6a58305085909c60cd8d47054e355c24580a500ea09c46a7810b21f61aec6a5842d8c02357a138c5ff04e209e613c83c5853a352213cd05701a63c2c14b8d4a84e34f84359819b1a8e3e0c2ff846f01f201941388d4920ae422c069819f1e16350c6a5831f06921e8c3cf908327dd09c69f086b30bfe066c6a382a71aae11bc07c806500ce09c413c8d4d078a357c3008ead1a950f16069848b0c9a491c9a08713256109c624580a508de03e4032807501d209c46a586011abe0c2c8058d4c84e301d4751830f1a9a357c04d82d5243907f60ef8d550336351c242810d03fa356c7c185c509961e2435f8d491a9e0a740cd8d470d7e353c07d86b91abe0bc423e87891a921acc086806500ce01d41388d4b1d46353413cc09b05aa41d2138c6bf1a9e1ae46af82f10f123524086827083fb043424281df1aaa019c03a87891a9207f46a782b702e24dec6a980e921f60ecc20a83051a96357c874890083fb1e246a4810d090a077c6aa819b1a8e03ec9f081fd1ff20a3c1578d4b04e2357c76d86b91aa2132c0f292af0b6a215a138c19b1a8e08a407d806700ea372c3c790830f061e8c75a831f1a9a505474085b51aa2079410a41fd862a1e246a4810d090a077c0cd806700ea07f46ab80a501d20a741388d5f262a0c341d7427183360c5476d83ae84cf3bcc20141fd83be35546a9841527c2066c6a380fb0f123524086848500ce01d414e81fd1d460abc6a682d514e907f66aa8475013a01940cd8d471a964c546af8edb1aa2079480792ae83bf066c0ef801f0776) (ReplayFast.packedGroup 6 0x2ec0938d45013202fc3ab901301ee354406581271a8a02642908d550c0240ea07bc3091a9a08b46e587a4819702ec07380d3024e351405f8023005202f40f681e103d635746a38d511df2066c75e830d1abe32c46a78d4b053214846aa9397218102ee0938d4501f6355405d81ed274d02ee014802300ea032c07483591a8e3a6412e8d5f05ca353c23980f701d602ec6a882f51a96049c6a2809907a64eba1acc25d1abe1e6c0938d4503c20f4c12e8d5f01ee00a40118075019603a407582f51a96018c04c80bf005e1d5c40883591e3216421e9c0fb1aaa032c0188f8e86b3049c6a281e1019603ec6aa80310e0a3e3c17a8d4b024e351404c80bf0052008c03a80cb01d203ac07b80bb06b2354207dc0fb1aae09746af80f70052008c03a80cb01d203ac05d8d5105ea352c03181271a8a026409580bf0062180423e857d1a8e07843ab83d3208e204481383430c8a1a1c38283a481f709746af80f70052008c03a80cb01d203ac17a8d4b00c6049c6a28099017e00bc23c83ff0e0a03ec6aa86010afa351c0f087571e3220442c8cd4d280a1a1a2bec0eb03363a642b2d399218232c207dc3ff0e0a09746af84790052008c03a80cb01d203ac17a8d4b00c6049c6a28099025202fc7dd8d5d03da03ea1ffc07501760ffc6a8425d80ea02ec6a8825d07ff05a41d243d380c60264823875725b60d0c80983fe86b3411c1a183a484bb00a40118075019603a407580bb1aa20bd46a58063024e351404c812b025202fc01887050e2a1c6436d8d5d03da0b0c6ab847701f715943aa880f0b2103de065812b025200c407b86111aa903de014807501960bd46a580f71abe4f0c6a793f3056103de0188127025204ac0658029004601d407482f51a96182c76380eb017635440318d45013202fc07d86db04ba1c646ae81ed0eaa1d6440787ed01ee355c161c649204d097635786bb052e353a07dc71506b20e9207bc1ed076e1594219864524ca1c142c840cb8176354417a8d4b00c6049c6a28099017e00a406a846b01ee03ec12e8d5517d2357c0658493091a20c46ac425d81f60a3c17a8d4b01ee09746a6846b01aa018c0938d45013202fc2478489092235746ab8d5f03da15943ac87ed10a64f24158c29b196103ee17a8d4b01ee09746a6846b00c6049c6a28099025602fc07d8d55091e12242488d5d0afa355c6af81ed0aca191c3ab875907a6404c3f68ad720560b0c31b836d18f903ee07d8d5905ea352c07b825d1a9a11ac03181271a8a026405f82b11abe124c24688319aba355c0f68d7327c641aa158c22d08d6049c6a280bf0036372c30087931e321f8c0f688311aba0edc2458d5681f703dc12e8d4d08d6035405d8d5105ea352c0938d45017e00a424180cb090a35546af8d5d0c0207b478c40f78176354417a8d4b024e04ac07c884f1ab2357c2418485090235542be8be901f632c407b80f51a9e082e1d58d4681f7351407c8d590902355c2428d5d0aca357c0cd8d4701f6353c0e4819b1a8e03ec6a78d4b01f235642418d550c02296456a820b056227f43958d4897d34f0c6a7829b23ee32c212ec46b05ea352c0938d45017e09740f681e11aba351c249848f090a066c6af8d551ab232c430093991d05097623580bb1aa20bd46a58063024e351404c80bf00361d5c83587592026419c3f6825d1abe2fa4244848b090235546ae8d590c0220c400983b31b96354c9e18d4f02e2147c658483188d603542028831083232c49ee903697d3049c6a28099017e11ac17a8d4b00c61d643f6825d005e0b3c1e9cd571abe11ac04c80bf00c61d643f6906b20ce1d5c40886451a720b0c2b28d5d091e12146aa8d590c020edc3408405094e10ba161c46b0062006c2198431076a11441f88d5284bb11ac0178491092612346aa8d5d1aae15941db8c0e81770bd46a58063024e351404c80bf022e00bc0f5825d109e0f4c81e80bb08d61244249848d0eb235546ae8d570fda159452983b706fe2fa421940bb84ba04ac094860b006209747d9884f024e351404c80bf03d60bd46a58063025204ac014802300ea03a47638757218600bc72c82cf1a9a08b416186610175396603186450a461b6c3258e589f67097442781271a8a026405f81eb05ea352c0318031025204ac014802300ea03a476387590fda0f4c81e8117005e35747d98d570aca294c1bf8d4d059e192c32286db08660edc2928d549f6735147d990278aee113a7d9c0630c8a193472cce591a993b1e7638d5d08f611dc6aa8d571817302c9c74ec78a4235542378d591d8e11d46ab4ec79f6612fc49f85230db50f4e12e884f024e35140f582f51a96018c04c812b025202fc01887551d8e35741e9846f0f4b14846aa43d3806204a4095825d024e35140f58099017e0bd46a58063109e1d54014802300ea11ac0748ec71aba1e943c7802f1ab244840868d4f19620a6418f86b307a6355423a8d571f6617fc78b901fa7ca35327d9c6ab0d5e192438986da9d8f11ec6aa83d387a60702427c023005201d407580f901d2121c6ac425d824e351417a8d4b004600a403a8d5f04ba03ac07c80e91ab2120c24284811aaa35746ab8565109d2fa632282cf1a99213e783930d109d09766af81271a8a07ac17a8d4b00c6026405f825d0f361d5c3aa906b2026203c8338be91aaa180420580132209))) (q (ReplayFast.packedGroup 6 0x1dc6af80bb1a8607a404c812b1aaa018405f846b091a124c24387591aae35746ac87e3076e35cc20140cb8176350c3438d4b0692353c06586871a9604ac6aa80bb1a86008c0148075038a35440f5846b08de40a40748e99196220d46a341eb9a9e3c9c05d825d1a8507160658f270d0e352c05d8d43109204ac6aa80bb1a86008c014807508d611bc0748d59021a3a646588ef51a8d032e79380771abe1a1c6a580bb036a4a2c6a181e90256355408b803100ea039c188830b1aa235341a5837f019607d40e2847b08ea11bc2b18d5d1aae356422786a1212e139c84440778d0e352c05d8d4303d202640958d55017e180423e87470ea2353c79381eb00ee32c41a585911aa11d463a3812b1aaa1a1c6a586010176350c17f8c051a991d1e0958d550d0e352c30080bb1a861d1c1a484f08e8f02ec6a186871a960d2403bc12b1aaa11f405d8d4303d202fc04c80610eb21f8c3ab90130d0e352c3008117208a411c13a93c3002608a46a784051a9201dc3a844f18256355405d8d43022e008c014807501d603e40748d59090a12046ae84f11aad1a1e01786870e8e3c9c6a783011dcd1d1e34387470176350c3aa8307061a35346a8834703e91d5604c80bb1a8607a405f86870e8e045c017828d068641f23a3c12b1aaa02ec6a18023005200bc03a846b08fa11ec2378d5f1aba356418792a122420a34074810d1e9232c2343c1b5017600bc343830d0e8e0a1419c84e702611d1e3aa8d4f0d0e0c343a380bb1a8607a404c812b1aaa018405f860f1abe0abc23e82a919621f9c6a4873902fa4be23aac02f0eaa0ab47e54755813202ec6a181e9017e1a1c186874700c204ac6aa876d1ab211bc3aa8fa12796082a3b6c687061a1d1c04c80bb1a8602fc011802900ea044c074846b198207241d58cd88e8f17fc0958d550176350c08b8023005200bc03a80eb01f23c9c0748d591a9e121424082ad1f9635746ab834309e11a1e05d81b5251600bc3438f271a9e0ab47e5833906c11a1e05d8d431aa2183c6af81270256355423e825d83d202fc04c811720f907d605d8d43013207a405f8061201d04ae12e812b03e919de2418d588c2302ec1a48d428b230c0c1848d4f1a9a3c9c14c8f18825702ec6a18349025515f614d8d4a893335447408d4c87ff02ec6a18023005201d41ff425d8062097420843ff9e26044c6a890fb0696352a1e9c6b30d6a405c6af435b807e03e46dd84af1aae11444b9425d82560d0c05d8d43005e039c14681e18692352a095c12b091e357405d8d4308d607c42418d5901f2045c05f84891aae0274822816f01aa006c81b9070825702ec6a180bf0062006c03a84110bfe04ac6ac81e11962066c1ad810d1a8e023c81b81e3051e09f40b787cb1a9507860f08d4f0062139c20880bb1a86045c12e850d1aba07c40ad8fa102fa3c9c2ff80bb1a8602fc9858d4b0c3618840968d5f1a8a11fc954425d83c2353c7938031082217fc2738fa7017602fc2958ea704ba3e8498581f483c304ac6ac80310822008c014807503c2044c41d8ce7220e19f2095c031082217fc05d8d43017e03e41e98d5d0a1a356c24c8cb107fe097475384251a9e1d947d0812b20261cfc6a5807b000a09d224cc19b03be05ec6a343ff87a635742868d5b017602fc12e87651f423a9c80984250e7e0e441958d4a87a703e401884110bfe139c05d8d43017e045c0f8847120fa02647228d451a9604b430d43919e4e4aac1acd1f51aa504ae014802f00ea078418090fb10763d2c0958d5885eb0bd403e432b8532257c17ac00504d9097605d8d43022e1434753815683c302ec6a1811700620784180830305fe352c6a88d4d082217fc4a88253a04225720f0c0bb1a8602fc08b8031004600a403a80e927e603ac0878cb11a8e05dc0f1904501323514096812f0c2104ae2368d5f1aae1884746832a824f02ec129411d8c36104207bc28d06860472065c7710f9e1d1a05dc0bf022e00c409381290256351404c80bb019603dc6af830506220c2c1878d4f1aa235346a58f2706fe018c0f08d550a4235746058d5714a611dc81741e1817603dc6af83051a9e0c3c6a58297062235441858d4d093202ec07b8d5f061e352c03181271a8a0c446a8830b1a9a0dfc11683051a9e3c9c06580e7013202fc08b80310f16420c837903120d60b240e284750c8a078207bc0bb01ee353c18182ff060235446a68d4b04ba1e2c17a85ff068a257217ac25d0f1602ec07b8d4f0602352c1818d5105fe353417a8d55068a210217ac0bb01ce1db212ec1271a8a02ec07b8d4f0606354417f8d4d06fe0c046a5822d0196039c05f8117006241bc81882c9038a191432381e18ac6113c6ab40f7825604a401780f71a9607846aa825d0c3605a4144425d83c2355407b8d4b0176039c018827d0821078608b81271a8a02ec07b8d4b061a35441838d4d06fe032c7938099017e0784658805f08fa1d5481e81c50ac61f3415183150722402438287071ab20ebc7b88d5c83c302ec07b8d4b061a066c7a840f78176034c00d80f7051e0a647c840f79e4e03dc6ae847f03c107ae79386011dfe4f046a441e18196018c0938d45013202fc83590670eae404c0f08d550c02372c009840a83c302ec073812b025200c430840fba206437c2ff803f0ced03de07b847d0f4903de0318f270196) (q (ReplayFast.packedGroup 6 0x102a093c30d076e1f6484684790c8e049c1628d491a323c2a093c4790fa60edc42885630fb2353c68c82ad0eba01dc03a90b71fee0eac6a293cb1a8d04667fb8d4481831f6472e40bf8226339a05eccb10182031c06480bf022e01d405e83052241045e03b802b003200b40528d5708ea35543068da6817f01ac7e840bd9a8e32c46a780bb08d601d407480bd1a9602fc7a48cb102ee03040648e631a92183c9998761215102fe6a38cb1017a352c23580bb029e1c6405f8d8f022e3f3c6ab84751aaa18842868d63050e454c6ad81ab1b6e18e4600411780ea1c6405d8177018201dc08c8837074a3e841a783570e7e0a8c8a840bf829e11ac03a85c5097a1e7480b86210c3e355423a8d57266a14b205ec0c1018e032472040bb861e0c446a58ef51aa101de03a8029004600c405d8d430256355403b8d45025a04bc05e846b08fa11ec23a846f1abe35746ab8d590ae2113c22386490db61c4c7b88fcf1a8e171425e8d5b061e0c14188817b1a96353c6a881fd1dea32c205ec0771a8a02ec6a180bf022e008c0148075024e357405e815b1abe1a1c24980e902ae356474c9131021a351c6a78cb102ee3e120abc0bd024e35740ad8d5f0d0e07ac05d8d43017e045c0ab8d4703c61d1a0abc163017a056c6af8687024e35740f581571a9604ac6aa80bb1a86018405f80230052066c94e93991962353c8af82530fc21f8c8098743065605440404253825635549cc815b1abe049c6ae8163033632c405d8d43017e018405e81eb0d0e457c72e93a31aad058e0ad8d5f02ae352c0938d5d004600a414781631a8e066c94e8cb10532353a0b1c0bd02b6357c34381271aba07ac0958d550176350c05f81170036078c1fe82530fb9056e0938d5d017a07ac03b8d450256355405d8d43017e045c00d8023005201d40ad8d4f226235640b1828f04ba351c0f183fd19624fcc085848b2066355c0b7809d0fb9097605e81271aba056c6a780bb1a86055c6a581eb017e04ac6aa86011f124f4a0b1c0bd024e357401180771a8a056c6a791311ab204ac6aa81571a9618040f580bb1a8602fc06581e31a8e066c2b2415b825635540ab8d4b0c02049c6ae80bd03d602ec6a180bf004600a49e180cb03c6351c0cd856f19624ee46ac40bd82ae352c0958d550176350c05f825d017a13c46af86011f12354418183091a9e35349e18e671e2e35643c987e31e0e3d646ab8f6d1aa502f607381571a96049c6ae812b1aaa02ec6a18117017a03e47938d591a9e0ffc18282ff02b6357c6a687650c02058a278c1571a9602ec6a180bf022e0c441858d511a9a07bc1a5911884bb055c6a581271aba01dc6a280bb1a8602fc08b85711aae027412e84f11abe0c446a881ef21e113c612e80771a8a049c6ae85711aae158c0ab8d4b0256355405d8d43017e18047c48f091aa2191c1848d4c84bb039c0938d5d0176350c08b80bd01f23c9c6ac8d4f07fe0c1417f815b1abe35343af87e904b9094e0b780911961055e0ab83071a9a026c05f83011a9e3c9c05d8d43061a35440f7811704a61d1c6a3425d80ee35140958d550ac615c44288d5684a7066c65881570602353c79380bb1a860c346a881ef060e353404d80d3024e357405f81170fba05bc8a68ea682af049c6ae80771a8a04bc09680bb1a8602fc08b802f03d6055c6af8c2d0d0e0a341a1907d03de35bc6a8415784a6049c6ae81eb0256355405d8d43022e00bc12e8cb1083613c42ff84090fbe1f8c7d087430c260a141a1817d02ad184e0958d55083602ec6a1828f0c2305f404044f184ba32c40958d55005e188c143425d80ee351409780310036008c014802f055e0a14143860924b9094e0938d5d03d602ec6a18023005201d46ac856f090a351c07481e3021a32c40bb81271aba01dc6a2812b1aaa02ec6a180bf022e1f743a9809d082e355c6a985711ed907ae011802900ea03ac07c80e9090a3562093c02f03d6352c093830d04a60d0c142825d1e4e184a12ec0771a8a15fc0938253068600bc0f58d4b061a0a34097812d185a09746a6809b1abe17fc14280bb1a8607c40958d5500c202fc08b80230fba1d6476d87e31ab220fc6ab8179209e351a12ec8f70efd094e0f58d4b024e0c3405d8d4303e204ac6aa80771a8a04bc09680bf022e00bc72887670fc6094c83e809b013a00346a68d57081617fc7de828d0c9e0d5c36d4253805e3c9c278825d1a9d049e0f58d4b005e354409382531e4e353c18084f104bb17fc77342539aa204ac6aa81170176350c0938e510ece1f8c82581eb1a9607c403b8d45025a018405f802f20fa480c0068d4d08160c1c2ff8da9051907ae30881eb1a9e04ac6aa825d1abe180412980bb1a8607c405f811709e2391483e42538176350c08b82ff060635346a8834b04a6394212ec1eb1a9e02ec6a181f1017e045c182884f0d0e41f412e834b0ea34f4c6a34687805e026c04e90611a9909760f58d4f060a213c05d8d4303e202fc08b874683d702ec6a181f1017e045c79381eb1962066c6a3825d1abe1a1c3a3c1790fb91a1e017809b013a35346ab85918c9a39aa12ecf270176350c0f8812b1aaa02fc0fac6012786032a0f5cf270176350c05f81c583e23902065c76b25b2102a03bc0cb00ee357c3438d4b0176350c0f480bf005201d4182884f038a4fcc7208cb0838b) (ReplayFast.packedGroup 6 0xabc0cd8d47054e355c2378e79012636b404882f51a9e034c06a8d53003a007c3f0906705e21ad4209828710221fcc88d85ff27590d6e6aa83951a964eec3008d4906b637421cac19b1a8e0a9c6ab80a50d6a0bc4337806708de019407c849700ea0abc86a87a30f4e419c17a819f1a86078c3ab92a511910bd623780931b5a02440698d53003a104c1d982870bfe1012148cd551a960bd46a482290522357c6e5835ba1064efa17ac2ed00ca03e423593bb1abe12342498d571aba02741db8d7306b601dc03a81e703e2351c6a1819b196239743f087e320261d0c04082f502de0ee2148c2ed062a12346ab84931aba35cc04e80f908d60a44658803d2136437c1c8c1e71a8d0c6e18a8d5f091a355c2498d5d1ae60edc04e806501f211ac11782371a923534175831b06b741ac1acd06708050c6e1ca81eb83e207cca08415982b212441568589063505662b2807503d503de03a848f01ee0c042b281ea81ef14346ad8425091e017c6a785211ac6350c75383910e721d0c83f875d0fea15cc14785d7051a03dc1a18d4502b2031c0f78d5107a60d6c1ac45d781f20c34183830f1aa235346af81ef0136394a2b9c289050e0d0c186815903de354207ac18d282603d41a1805f00ee01d42b98d4f06024fa47a585d71abe3564311905508de11c488b8d5a8c470a846a4860f1e41175e089830100ea11ac7a590fb022e357a2b9c31525e901be6a790e7031a504c1048f2700de01dc186835506ae0d3c2b98d430352175c8a8886504fe22122ebc34300ea175a309cd4f05460634a0983431e4e01dc03a80a325ea35441aa8357069e350c8a885d78e721d7477e81528ae70a8c0c6941304120d0c793806f00ee0d541ab834f1a8606a482c87a70ae6175c8a887390eba40640a745738bfe3ad47c04565821e351c0c68565055a42da2b8c0f31ab915967908d49007a043c6a381131ab2017c07580d328260a8403c82ad20fe0a1c794940d1a9a480c9c494108ab3356c2888d5c89e344346a644bda8260852200c03d01d6247403e8d47053e043c6a743ff85320bb4793807700ea41fc8418081065605bc75383b9868605b218cc3bb1e4e12cc35a878685b3354c01f842505320f4c6dd879084bb350c0f790f484a7107421185728187030c6a541ab8bc617f20b1c03d05e23c9c860807d1a961ce4035908d00ea0bc416290c11a9a3a8c6a5415b878e17f20abc30f0c1e243203fc07f1a9e1ae4243849702ae034c74c810d1a8e32c40ad8d4b02c606ac6a6820b05da06347938343057a1d8a105cd4f1a8e32c46a5820b1a860bb4151805f031a3c9c03b807502da03cc6ae85150aae414c0f38d5526ba1d4c2ff84170c8218ec6a985fb057106ae03f8d4f092e055c74c8d47021a32c424386b902b6352c1058d4302c60bb4151805f031a3c9c03b809b0356094c1a180f31aba155c82981e72016401c9ae8d49007e17fc6a985fb0c75094e03f8d4f05da0a8c793902b21061e8c16c831884170d2441a41ab813601dc03a851102da35741a1905303ce42120b1c4870d72055c24b8e99021a32c40ad8d4b1a9e0a8c03b80751ab606cc0d58d4d02c640ac394834325c506ae24b81571d3204346ad84870d7232c40ad8d4b1a9e0a8c06981ab0bfe18346aa841d2146414c23a83af1aba355c32686ac83571abc7c686410c760ae412a82cc82b7353c1518d47031a034c793860f1e161aac6a4864525ce1d847a4817f2821055e6a786b9090e01d40ad8d5b0356094c07480a31a9a082c6a5860f0d5e1aac7c6815684a7356c033806900da32c40d78ea71aaa1074437420b852e356c0d586b9090e058c78b902b0bfe0d141a486af0d5635446a18f8d02ae0e020b1c29705da3c9c0b141ab9e4e0ba4188830b061e35446a68d4b068a0a5c8158163a10640d43d1873906320b546a487891962064c0408423083a354c6aa83bb2081056e35c84870996131c6a78f2700ea17142e58d5d1a8e414c0f381631a96018c14b815b0bfe06ac1058311061635446a683450f1a480a105c6ab041603a20d5c06700d2434465841639a9e3c9c03a806b061e183c4868ea305521aac147910a82b73c9c03a806305da0a5c40f935d1a9a32c4051830b00ce03a203fc6b9090e01d4089815b0bfe0724307860d1962352c6aa805f098e132c14d807f1ab617142e58d5d1a8e414c0f380f5031a10046a9845b1aae058c04e8d43278e01a47cc407f853610740c981ab1aa6116c6ab8475076e101442b87e31e2e1d0c6a6807f1a1639da0d5c03f076601d40c9829b20f201fc6a1873900d21f6405f81170809056e03a848702260c140f58d4b07721ae40ad84c7099617142e58d5d1a8e079c0d58cb102c6350c03480bf04174dbc67485590c7507ae156890c83574fcc15b876e82c705e407a829b1d860e9c6a8415b890e1ae47bf815b00ce01a40358cb11a8606bc7538d4b069239fc435415b890e1ae47bf8f8d077201d405f8157a6de18ea095c301050a0d546a1817d0256355414385ff00ea183c6af8f4b080203d4105412b86020c6a093d08d0cde01d4186812b1a9a191c0938d550c2a360c6a482c51a9e0ab4143802b0b1220ec6ac412b88f219bc214812b1a9e0ab4794849b1f7904ae04e80771e4e04ac3b083551ed2350c3f381e9029f33b46a2412b8fb217fc30a8d55076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e46a585ff1e460cbc6af80e706060bfc3008d4d1aaa3ddc6a986410c7a10441fb8fd3228a0ec46ab819b1ab2119c75b419b88f2004465880f9084230949bf417b80da05ec07441918bfe01d403f8d5f0c023554241883b02f700b42084179855a0c040bc90c91ab105e62ff82ad1e52353403a817b1abe0c0448681791aaa00446588eab08361fc46ae848b0cae355c323801119623c846a482ad05422ada0bdc2ad1e4505e618080111962056433b415582de05b208dcfef050d030e16a831c80cb12047838d5680c742d46a24061a012357a008c19b1a8e018c6a1806103c601946ac80f900220a3c15b82af056a353c6a58d4902f24f841a48e730f1e420c8098fa10f061e8c0a98215063e00242518756802301946ac80f90336351c0318d4303c601840618d4f27c2046c6af80111aaa183482083f7003e08146ab80911aba3b8c2dd877d27bd00460cd8d4700c6350c0bc819b1a8e018c6a180651ab203e40618d4f27c211bc0f18ef302aa37947c28e43082600441a18d5308163a1c2ff80d3051607820aac0c31a9e4f840318d4300ca3564237819b1a8e078c07c8ef302f6356c08d8d5f054e355c246809b001200346a6815504ce102c185864d2096104c2ff86ab0f02354c1388dad1aba16ec9ef417b88de078c0bd8419032200346f2411b8186353c9f080651ab203e40cd8d4700c6350c0f1806108e61ad408d8d550392356c0bd926f270907266aa80651ab2083c6a593c305220d6a0c8c17b08320bd208dc0651ab211cc0618d4f27c203e40cd8d4700c6350c0f1806102f2077c6ae85bb042a1e143be87a70fce435404d8009052e35348888d4b06864b72061c19b1a8e4dec0328d5901f2018c6a181e300c2042c0618d5f08e63e1c047809302f2352400f81ad023635549fb8d4b06920bec7088e72823701946ac80631a860fe410785830e55030e0328d590336351c03a8981023635541538d5680cb018c0cd810d00ca353c15b868500ca353c15b81c90d7e19042ab8e7880cb01fc6af80631a86066c6a3810d02f207f46ae847f0f1235240f1806100ce01d479393e100ca030c1578d4b069239cc71d90831aa24f1483540c380fe357c0318d430336351c0868179011e007c9fb80c280cb4f84793807f1abe018c6a1819b1a8e05e40fe8d5d08fe078c6aa8359003a013c7798d531eb20ecc6a5840b055e17fc82f83430511018e0318d590f1201fc6a48d5f00ca356c0cf85151cf23ac48958d551a9e0abc6a990651a9501960318d5900fe357c08680651aba11fc13c87891a92066c6a3806700ea06442dc838d09060e546a7829d042a1e143be87a7101a3ad42c78d4d0e0e3a046a84395890607249c1883c871b066c6a380631ab201946ae85b9032201fc6af847f04f235541ac804f1aa6375420a87df0f06200c10a854b1a9e1bf415b81c90d7e190210acf2704290d6603f8d5f0f1235240869037011e0a3c157872a80cb066c6a381fd0a22019213cc19b1a8e079c6ae8f8303fa01960c88d5a80c7066c6a3806303ce35742908d55054e395c6ab406380ea018c6a782b702e2042c9bd8065023609e46af8d5d0a22122c2908d5b27b23862032c19b1a8e355c1538d550a2a01946ad42798afe018c6a781711aa6066c15b937b071a125c03a811b1abe09e428a883d0786356c2e993f7083e2acc9fd8d4a84f311c42bf80631a9e05c46a9810b056e0e3407c84970336355420983b308061f7c833880f0fe6163c25986750cf2024c2c5819f0ba6249a08dc48d060a4fca032cd57092e018c6a782b702e2042c6a9846308aa4fe49ff4063871a4f840cd80f900ca355408d816f03be3574238819b1a8e05bc10a877d101a077c6ae93e1062a0594292851d0b1e1c1413c87e700c6352c1d782af268509e604d80991a9a35143bf83ae8237351c07c84970a2a14846ad8d5d0ba60644238887b10ee4092032c19b1a8e0a9c6ab807704f2354c033804f1b3e11bc03280f9023610646ad819f211636b46a4828f0a2e142c8058f0f1a99046e0cd8d47054e355c13c8d53077a013c052846f00ca0e349f0806701f201dc03a8359001a046c3f38d5f0efa1fbc2468215095a05bc228816d127e4a14223438d8336351c2dd85bd0ab10d660cd8d47054e355c13c8d53009e0ef4237806527c20d6407c87810fe641ac10a84ad124e064422890fd1ab509e6237806527c2066c07c807700ea104c1d98279033e422c0b68d490686100c3f09067202641ac14e8e7311664c5c6a542798826066c6a382a71aae11bc03293e101f2356c2de819104f208546a587810f0a1df414b93bd0f4e1f9c96d831f1abe026c2ff86b30e6109e60cd8d471ab616f41538d570826125c13c42f583c6099a13cc19b055e0294033807704f20a746a4822f20ae013401a80d301220f248f486a9035909e62ea8ab2841f0abc0cd8d47054e355c1fc82f5033e350c1079067071a353c1dc8d53072a17fc737827906b50ee60338077009e3a1c6cf80d5045e0f141ad439588de104c887438d88de05c40858f87235e354c6a4834308260ecc2c18ef70809083e17a819f1a860abc0cd8d47054e355c052806500ea175c1ca8d4f27e6042c7c391af1cde35242ff820f071a35421cac7810336351c0cf8d4303c611bc03280f900ee0bc49ef906b0b76026473d8d5c85eb) (ReplayFast.packedGroup 6 0x18c0ac90ab282e35220acc0111962354c20b803f00e20c3c6af847d060e353404d830d1aa20ba403180f51a8e0a8c79380111962437c0f593ab1aba42e47b840f980e20c3c6af847d060e039c0318f27002232c42ff860904fa0a0407c8d5702ae354c01f83b3082e030c30e415784e23c548f140f99abe35340088cb10852191c32c80c3156e105c6a98fad1a920b5454140c380220a8c658407180d6018c0088cb100ea030c6ac90511aae03e46aa82a300e103e60618d5900d601d424180e9005a18540d0407181863564035806300ea10a407c8d5d090a3a8c0748d4d00fe357c323807100fe357c2428063002232c426593f102c6186445a407180fe353479386b300e219546a482a9118903e60618d5900c60044658807700ea03e420e807f1ab6357c0ab81eb03ce07c46a38d43033a05b20abc2f1076e11d404e8f27002232c402f906b20ce102c1788f27013a0044658805f0eb21fb43b4879f0e7217fc7858d4925f2453c093c2f10b960c7c35986710986114421740f988ea02740618d5900c63c9c0088cb100fe357c17880f90e5a437c2ff8fa281f30044658807700ea07ac0f981f11aa2350c093816d0e7205bc04040c380c60c540088cb101f2355406185ff0c1e357c9cd815705460044658819b006e00fc01e81c51aa5055e0088cb10e721f649e640c381f235540318315002232c403a8f0b1a9200f414f819b0e821e9c9da80c3050e0c6c48640c381f2355403183151e1635240088cb1053e00f40cd87410f4e4ed46af8f270e761acc0618d4d02ae1d82061c2eb0185055e0358063062a004465880751d46184c84d8d4681f3018c7938011196218546c180f71a92357401e829f08e203e46af858905e21ad414681c3068607ac6ad83f71aae027482d826a81f3185403a8065892205ea031c0111962353c03280631ab203e46a583010c2a056207cc01119620a6c0318d591a9e01940368179002232c403a80f91a9206946a68f17206a1ce40fe81571aae029407483050606357c6a884731c71055e07c8d49034a35346a781791e2e40d439c81fd02ae018c6ac806500da00446588075085211b471c8d51060603a446186070c1a19646af8647118907f6179809b00c635646a78065002232c402f846b091e38e44098d5c834b055c0318d591a9e01940368011196201d4883820f209a12243598d531aae00fc2108dba81f3018c6ac8d4f00ca01b40bc8011196201d407c415780c635646a7806500da05e40088cb100ea0a3c15982ad1a92352c07cc0f90e7240d4a078dd11a9a357c248910681f30044658803d01f24f54869842502fa09ac6ad40639a9e01d4032848302ae018c6a54157855a0c0430a890c80c71afc032848300fe357c03a806d220e353417b817902ae018c1974157845a00446588075051e0acc190826f1a9220ec81a803d01421ce46a2901b216a1d42032c179002232c46aa806502ae01fc35f8d5f04f2352c17d828900c606941978d49051e00f4114826704de07f481a8d470e72406a031c2ff1a9a0c0c6a88011196201dc03a81c70536018a144c3b7076620ac6ab427982ae01fc6af8065002201d403582ad0602243498790fb220e218405080a51a9a35146ab8647122e0dfc6a88355075606a466c888684e3116c263426788fa161c480822d1a92342c6a641fd802232c420e84cb0b96356a0abc0651aaa05e403a8d5903fa355c0ab8d4d0146441c87d8d4b00d2350c0088cb121c61f8c3a1841b01f2099c39982f91aa20eac458937c84cf078c0f7875082af0aec0fe8d571aaa00446588d590836019403a82671a960ab4755815721f619644978d5e84cf05e40088cb121c61f84809829b1e2d07f66ac806500ea029487d8d4b1aaa05e40fe8d5f060a03a4012901f08de0044658841b01f20bcc741420f85fe0cba0fec01119620bec14d8011196203e49db419180220ac2032c1791aaa019407380111962064419782a1053635246a5825b0c4e3c820c8c1791aaa004465881911ab203e420d81fd091a355c87187e30e8602041d6914e83fb11ac6aa8011196205e40c88d5901f2106c39387bb1abe372c6a581fd1aae122c6ae87f1273d07f62358d5502f2004465881911ab2106c07c87bb0e4e357c6e58d4b00ca438c83387e308b21fcc3a186b3033612bc01b803d08aa07168968d48832305e403280e7219101960088cb1051e0acc1568d491a9600f40c88d5f1ba21e4c81a87e30e72066c0328d588337106c9ea4191802232c401e807f0bbe35620bcc179032235520bcc5ff02f2356475b8f7907ee119a0bcc0111962066c1598d49007a0a3c0bc8d4b01f207f4235848f091212446ae8d571abe0bec16f820f084a356c28a81c51a85083e04e80f9002232c403b807521be08160f6811883fb0044658819b0566352401e81791a960a3c2ff80751eee354c21093d50e7240d49578d51060605ea0c8c1791a96066c19081911ab20ca40088cb10566352401e828f083610b49ea8d5d0e721cfc81a8783255e3c043a841dfa64a351a0e1c4250b6e070c9ea41c98c8e125c23c803f0842115c1da83dd26fe17cc8b3419b82f2352c2ff819b0d661aec35f83251abe356417d86011aaa03e403a8f4b002232c402f817b07ee123c6ab8d5d013a147c6a8870703e61d643e886831be619149418d4c8337)) (q (ReplayFast.packedGroup 6 0x357405085190a1a03a4970882c818301846a8800b000a35640388d55002232c4031805b1a9602ec6a181f11aba14346ad8f7705b102ee0028d59017601c46aa805b1a96018c7938011196214542908d5b1aba10942db83f707fe355c3f984ad06321152030c00b00e2045c6aa400b800a356405d80711aaa01b4031805b1a960bb40088cb105323c9c03a80611a9a03046a9803f084201fc86f8739013a002c81a8d5704da122474083451aa103060388d55077601846a680a3000a35640388d5500da018c03a80c108223a040748d51061612c2060c0111962017c0318f2700b6352c17680711aaa12246ab8299091e3574771879f000a35642488e4d1abd01860028d59017601c46aa806300b6352c176801119620a64793805f01363c6483585ff20fe01fc6a983bb0382018203fc03f08424f52002c07f00e23554241806d002232c4031805b1a960a647938075000a055c7408d4d01f617fc7bc8d53007e03043f5907f210601e40a8902a818301c46aa848301f617fc20883b10182355c6af807500da00140ab8e811a9a191c05d807710a610bc2b1845122c604641028d5c823314842e48e6c81f703046ab8d5f00e23554241807500da00140ab8e811a9a191c02d8d4b045a02ec03182ed002232c414c80771e2e1e2c3c9906f0fd21f4416486810d66131c22884310ac606fc08c40058182355c04e80711aaa120c05d806d00c6016c6a582ed002232c414c8f2700ea03ec78c8005093103ee031805b1a960bb479380c11aae02740088cb100be02ec3ac87ed1abe1da43cf80711aaa120c14c80fb0bfe3de420882531aa60ec46ad803f0a2a401c6a18177024e351a002c0bb00c6016c6a582ed002232c414c8f2700be01dc03a9063208e00141a1834b200e05546a141579aa2045e0f781f3275103060388d5507ee17fc02d807500e23554036905100c60c546af80c1062635441e180a5090602ec6a582ed1e4e01dc7d38f891a8614742908f0f0e4600d401b80c11aa201c46aa80bb00c63c9c02d8d4b05da3e246a185211aba1c1c0f985151ab60f0c241801119620a6402f80c3200e39a4469880f1e99030e0088193196103060388d55090602ec03680111962018c02d8d4b05323c9c03a8e811a9a0fdc2ff81571e2e207c6a99035007e1ce44af84231ab614542868d4303e2357205dc0711aaa02ec6ac811702b2357c23c87908177030c6ae806300b6352c1768f27002232c414c80c1017609746a880711aaa01b4239846d1abe355c0528ef882b301d40388d5500da045c6af84791aae4144235806300b6352c1768f27002232c414c80c1017609746a88e810cf9045e0618d5d00c6016c6a582ed1e4e00446588299018202ec12e8d5100e2355403681171df1030e031805b1a960bb4793801119620a6406080bb04ba35440388d5500da01d4238847f08ee35646af8d570622414205dc0c11a8611ac0388d5500da018c0088cb100ea449c6af80c31aba11c423b8d591aae41441fb80bb0d26452c6a340c380e214346aa40c180e2355429090531ab901c6060805b1a9601c46ac80f900c60bb40088cb105323c9c03b80751c6a10746ad80c302b20d0c0b18d4302da14440ce83911ab9058e0ac805b03c105461a1807700ea05bc0a892e282b301c46ac80111962018c793805b1a960bb414c80f900fe357c71a84171aa609cc3c987d1255a355c24091e304e2191444940f98c0201f2061c0c3018311d423d8d5701823572061c0711ab2018c02d8d4b05da3c9c0fa807c818301c46ac8485002232c4060841727e24ecc26240c180e23564031805b1a960bb40088cb105323c9c860807d80fe357a038c3f900c6016c6a582ed002232c414c8f2700ea4ee4148841b08de357c0388d4d01460c2c07480691a86030442e807c818307bc0618d5080e3016c6a580111962018c14c82ed08de3c9c20d8e350bfe4ee46af83f9052208b40388d51062203040618d43070202840528d451aae07b41db8d5d0e32144493283ff0c8a1e643f582c9037e10ca061c31100ea07a46a280a11e7203a2060c05b1a96026c23780111962106c03182ed05323c9c03ec05f22bd01c602d8d4b045a11bc0088cb10836018c02d8d4b05da0a64038826d0f2640d439c895f000e0b1a038c05b068a352a02dc0111962018c793807105d20c3c6af83071a9a016c6ac80c31aaa106c03e8d49062a4e6c9f68d53007e0a8c00880c11961030e02d8d5900e20c1c6a6830f1abe0ba407380631e4e004465891f50c2a354c1fb803f0842355c0ac81c88183066c3a087a721a901f601e829f05aa433c03e405b80e20c1c6a6809b061a35441878d5f05d2018c0088cb100b6355430a81a107ee0f1c6ab84790c8e030415490ab068613941a98d4303de416a060cd4d1e4e00446588d49053e0fea02dc071060e353404d830d1aa20c3c6af82e900c63c9c0088cb100be11f406080c31aae478c1de845b1eda191470583f12756016c3ab8d4921860b12061c071060e35341878d5f00c63c9c18a864701860a3c15492e6818701c41838d4d061e357c32380c100c63c9c18a80c327da4b9a060c071060e353417480631e4e00446588d53007e105c0ac80f91aae030439c82a300f90566793801119620a3c154807d1a921d0416a8faa81f300446588d53082e03e403883071a9a) (q (ReplayFast.packedGroup 6 0x32c403c800d0002002a007c75d000e350c03b9169029d003600280071a86078c6a38e9903e235740758011196202049cc8425280e3552005c00b1a9e001c6a180111e3a32c2005c0071a86001407580111962043c6a381e31c8100260038d43000a03ac06a80111962017c6a881ef001e353c089810f1ab2351c0bb80091a960d2c15e800b1a9100260038d43002232c4002800f1a9e043c6a38177001a35440758fff1a9200f4030903f00f200247274061802232c47ff8d49007a00140038d43021e351c0bb81131ab207bc075805f051e3f2c96e82391a9a480c83f8eac801f00340088cb1001e0a7c14c80711a9208bc6a5400f800a03ac0088cb100be001c6a18d5103de01848359083209601ec6a5834b00ea003c4a8407b801a0044658807b007a352402dc22f000a034c02d407b800e350c6a881ef002232c402f800501d6018482e4063802232c401f806280c300346a880071a8600140678011196201dc04d809d000200246a68d5700c23524118926b1aa601c403187390eba05f40ca4075869609b2038c00501a60044658828f05320a146a54063800a03ac0088cb100ee01d403f80791d32077a030cd51002232c40038d4302fa00446588009000e350c0f7800501d60d1c030400d801a3542030c153203a4be2006c00d0132351403b8075038d00360038d4303de00446588343001a416c6a74013845e0efa006c00501d60044658805f000e350c0f7906b20960d0c03b8075021e351c0c493e68017002c3f3906b208a1ce48418003001e4aac03d82751aa6106c2ff8f771aa9002e00281131ab2001c6a180eb002232c404d80091a9a054c8268fa11aa61cfc9554007800a00446588007021e351c0c680131a960044658829b0026352c0059035001a0d0c8158d4d0df60014003810f1a8e044c6ac80d3002232c46e49303044e142c1368d5b018a4152009c01119620014003810f1a8e00341aa8d5101ea35342b282831b9100360038005002232c40068d4b0aca1bdc009400d80ea01dc0b68005000e043c008800d00161f640028007021e351c0898d5901d600446588077083611bc7768e5d0812357c6ab85ff26463534179875303ce15c2009c07500ee05b400587d9000a001c0898d5901a6004465885651ffe17fc6a4803d002633ac28e8d5528163a52009c005002232c400385650bfe044c6ac810f051e177c006c1b30a2a3552005c005000e043c6a381131ab203ac0088cb100ee01d439c800b1a96159437b800d1ab614542858d551fde106c0098fcb264a0a3c0404013800a001c0898d59021e351c0068d5b0a2235742dd800b1a961df407580111962063425e400d800a004465880070016352c2b286f70e72043c6a381131ab203ac06780cd00ee10940c78401255635246a98fff045e0d4c1df400b8e720044658829b000a001c0878d470226356407580111962002c6ad85151aaa106c0c68080801710940c78080800f001c6aa85151ab6353c0058d4b05da00446588299000a03ac00984251ab23a640068d4704a61e0c0c785ff1cd1004e0038d550a42357428a8d5b002232c46a7800b1a96001407583ff0f021fcc0068d5908e216dc25684b30632115435a8996801b001c6aa85211aba14546ad8d4f002232c400281111a8e063c0f385b90429001e6a7800b1a960bb40088cb10532001c39c87d9206a003403080f904de004c2034061800e1ce43ec800d1a9e002c6a582ed002232c40028299206a01dc03a8d59022a11bc201801304da0d0c870400d800e1ce46a7800b1a960bb40088cb1083610746ac8d5b01f214440068d5c800f00446588d4f0016352c14c800501d601dc03a800702da05bc97c80790102352401f841b083a354c6ac8e991ab6082c2fd855126a1001e0088cb11a9e002c6a58299000a03ac1a180071aba14446ad841d01860202003c2ed002232c414c800508f601840f38d471d324e640cd832b000e0b1c3c94061800a03ac0088cb100be032c07c8d59083601c2005cd4f000a03ac06680111962017c03b8075001605b437d835506a6354417782a300c23554031873922a23ee40c68d5d1a8e11ec0f58e99273201c68af80010335018e0308d551a9e002c03a807702da0d546a882ef06a61bec03185ff0c12003436d851b1ab9018e3e38011196201d403b816d05460d546a882ef0686001407580d300be3c2c6a480631ab614446ae847b03d6402c77183931a9a355c38393d11abd018e0088cb1032605fa030c07500ee002c0b683530df6001406a851d093a0472005c00501a605940058d550a3a14947f786150519002e0b2816f1a9e001407580d3002232c4005873925f23524117805b85520a12005c7d902ca05bc6a7800b1aba016c17882eb1abe500c6a6405b802232c46a7800501d6034c00685ff1e161d842788d48801b11ec3ec800501d60044658805f0812102c20d800d1d320e443f3400b800a034c00880770a36148c0798fef1d324e64146846f0b19001600580711aaa00142478d5d03e2350c20780ba800b00146ac80711aaa01b40088cb100c6016c6a582991e4e01d40308d511d02353406085ff1e2e40d439c80fb0a2a356c0c9916081f70044658806300b6352c14c80051ab201d40388d5500da01846a88e811a9a03042ff8f17206a1ce403f8d530016350c0f481f11a8a) (ReplayFast.packedGroup 6 0x2f0432e8bcc850327ac33189ec84fb0d94742417789c605dc70642798ec20a341878e0a84eb24fc2ba427389ee0d340ac4271869a0d02137c4e30b4e35f4379871f22fa09b60ff886884d709944514267a252164c04685d084cb14441098e0c84bb45b465040afa252164c057425389c6169c9b68d7d0de633dc109853111461a648c142398d164db2118c5af1d4108b609681cc844f04fc0a0803483171b940c5421588764dca107c22125dd082e2298f0c831f044c0c740c380ce030a102c46f1b4107f62f582ca83eb154499741f38de64d5a0f8c4db265507be7f1923883db0ce492b41eb873a483a0f4c36d2469079e19b91d283cb015c7ee41e386023ae20f0c217075d077e36890a0807f00fc697841d08321054696403f807e077c211841f1a69077e7aa84251a5500fe01f8f5683b31a4485c40ad8b5602b20e4c2830481071613d827f0d55070e2aa9196800f0844003818282c7058c27e41bf87da38920d2c3ad0d81067626f8061244d00fe01f8f5a83371b6419b81c710f9065609d81d883270fb402ac3f300aa11920c8cc81037629b20c7c487223d062e2ee867b0c0506260f381e510a90606045857882ff05fc07485ad1b0d05fe2d58e92825304a419d417b8cae194418586ae82f3172c86640a7814e0b6c6b24177842614a20b3c74d197d058e2e68f7b0b9d0566199834082af3e3428890dc82ab0d841b1830d0235054e1c58b2082a305947fd8063248a49d20a7c5a70257138c6994127a436301c1eb8c38823b3d8c9364119887e410a08bc541093e16147e0400d8bc6003c0d588750462014c006410fa5364cdc66841078c1e4b4a07dc6f10b421a8c38d40f99fc603de42c87c1100e15a41c240f5838e073410085748197032c07a8abe814f029c16d8e3d05c2392a07acf1b01960f5455a40f385c20b5c76740cba0ee3c6a064c103016d031e02a89e0818b1a2c85c40c382122252060c6f10e3d02f624084468177066c237896e813b09941ae409b843a3fb2040c27b072e490a03fc68b037901f62c08709102a170203dc033059a0b4c185900c80f301340484077840e226203ac68b0e3901c63478d2080df0f9c281406380ae01340d740618062007c0a1405f827204d452a405b827204d4528403f9a5e108469b40139a720f04328401189b64ce2007c43f0cad003605980d3020e3f14167400b8dae1b3c1af400999ca06040c9818a800f0c4475d40058a16145c7f740038d4e1abc2468656800300241a1800b1a96001c6a18001000a000c7ff8d491eca353419392dc800700440018001001a0012004c011000600040028009001b353c08a82f100f900260058d4b0002001c6a18005019e03340088cb100ee15940068d51001235347b282f71a92357c7ff822f054a187c1a7800e801300346a8800b1a9600240038d43002232c40018d4702ee00140758077046e33b46a2882f006e00f46a482a504b1003600281131ab2002c6a58009000e350c0088cb10006351c0bb80010192031407582fd1cfa357c03c87391da23952005c00100ee0be46a8814f000e350c1a4800105e6353400282ed1a9e00240088cb10006351c0bb80eb105e00fc01e8d53209a3522004c011196215f40008011196200246a882ef05fa353c3118d5e801300040648011196200340048f2c800700040648005002232c40878d4f05da0bbc6a58d510006003414f80091a91000e0008005021e353c1778d5105d635341788d5f05da352c06280111962000c0028e99002232c40878d4f0016355420d80071a8603ac308400b80020bbc6a882eb1a9a0bc46af82ed1a9603140038d43000a03ac0668011196201dc7ae834f06ae05f48a88003a8121ce2000c0071a860014075801119620004063800b0006018474c400b80de353c0088cb10532002c6a54003800200440378005022a004c6ab8d4700b635540038d43196201c46a580030e721d7481a83f70bfe4ff441b4013800e350c008847908ee004a001cd4700e2352c0038d43002232c40bb806f000a04546a7805f0002016c6aa80eb00f2018c0018d531ef217fc9858fa1106d01c6000805b1aaa001406990c7000e350c0088cb102ee01bc6a7800501d6059a005c06f1a9e00040088cb100164e72037c001018e001c6a1800501d6004465881131ab201860308fd080bf000402d8d550686017c6a5806f08e611b44cb406f800e350c00280111962356474c81131a8e20d46a7405f800a0044658805f1a9201846ac8e990226351c6a7829f00dd018602d8d55002232c423884731aba357c31080f680bf0014069805b1b06355202dc0071a860014008846f08fa11ec6ac8e990027357c05e8d5c801708bc00280d3051e0a1c6c1860f062e3552004c00501a608bc14782870df2033c0668011196201dc1a783bf0546354c0958d4e8003001406780cd002232c403b80090002352c005828f001a0d3c1ab82a30542353c6a4822f001f004c0958d52801b0a3c0038d43000a03ac069801119620a2c8008d49053e353c089810f0c2a35646a383fd1aa9002e0038d43002232c40be800b000e350c0f48d45001201dc676400b801200046a5800b000e350c00280eb002232c402f9007000600f48228d490686016a005c0770132053a000c0111962001c6a1817d0012000400787388003064400280eb0022)))) (q (q (ReplayFast.packedGroup 6 0x52c0d4820907560d740a286c30dc61154099414580d201ac1ae8365004214dc03684cd0afe14c438f84e312161604376413381be14dc004840509ea1ffc4268d8b0dfe1b8c0d183290266199c0a241a3915a39fc468414591ae39fc475413392fa39fc48240df828a037c0994145914a04cc004806b00d2019c0118017128e052c09d81a908760eac010835d120e002420288cd065225e4498840109560d22099c00900d2019c1d681b081bf10bc78f843a81bb101406f4009826600240a280dd002e008c0a18533080a01ac033802511620ebc4458863071223c46df82b91cfe10b4315826081bb037406785cb0449051609980090a66125c2028145041208842008021085e170c40b88190ff2211c0d188cd112222dc26b86fe8347205c3fc86350c5e068c4528931128e25a409d91a4828b01a40338023002e06a478f842f0295037e1fe88cc801301a40338023002e037c0a281430012222a06fc0df028b01a40a2840904f9037e20280df019e01ac03480670046005c0a1840b07fa217c00482b90166219c439886f1eea14ec1ac440b8046005c0a18cb2841f150429b891e8347206442388170ff23f9c37f892d12c2251436191b6826710140358067034604cc205841d119a0ae4033820f00d601a48f5841503be140a20ec067041e01ac03483fd0572105428181df11e1105601292cc8817068c0998023002e102c0a1437180da01a40338ce319ba105472d4133834601b4034813306e210bc26d8cb30a660d94298857f118222c41b6843287fb0ddc43143718266068c1fe80dd019e222c11288b08267068c202806b00ce0dc446682b9048604cc21791ea826704cc035806906ba246473f897f071222ec03684070afe05643d48f610e1a1c3c372866f08390dc601081a300da01a421784db06e215041b285310afe0db41bb843380d601a4435835d1cfe0e2442a888e86e310bc010886f0a8a11641b888ee8347068c219806900ce114c0d7853308a211641b688ee88b301ac034835d1cfe101c1c4892512691146229806700d206a41048451035e14cc0108433080a01ac22c846b1cfe0d7420388d1071215fc36f8e1c88d70db4456445988a6019c03481af0a6601ac15c8d89084601ac219806908d615fc22c835d1cfe0e2442a885b129511ae219840708b30db422ad0db112d114e228840500da01ac03480670ac20024431886f0572362401f4451886601a4033843b08a221bc45880090b8e101c478445188761014036806b00d2019c228803f0012114c43144518876037c067806b00ce009c0118017004a14cc42f842307e647f4133831d059a4574705866f08a2171c20388fd08a7362415c445188760ebc2e888b107121674836443b80d2019c11081a8886722944a38067126201ac20288cd057236240118017029604ec211c06d00ce333c7148e23082e334a202c375051e107c1b484050846241a218c22100d2019c2048f1f035110be2a8827c885b222c444888f2282220a212c2a105363b32211c3a711e9107e00b802504b11016202829b1cc110768bd897088331c0c20388fc882b108466f440b8ab610260348067044206c2203c06d00d601a40ef8daa880b019c730829308070a5c67e434980d601a470783491b8d100607080cf22950ffe68786d51a650a7e14f8d1487fb15448f843f9983a198459643f18ca2195c185930287bb12dc25f8de0821f043c94d81bc87a70dd453f43c986ea2ba20dcc1b9100107561e481d503a637c21e4c00103a236320ebc36d173506e60dc81d703a235aa1e3c36724950f16648914318b90f0e05480008783157409d8270877f15b424592608777089c28043b98cea1f5a1dac4eb09d200d21d8c5d503f61732167c5e3059e05ea1caccbf00b217f21c9c15917c50e4626086c0840b1e54131835e808b08143a58044871b106c85142d79da6365416b8edc870b17b42f7822687033f1461b8d3285ab0b547cb43678a7614dc595435b89c614aa1acc0011c2e0b5c70d435780be04ec4c7434b9afe00021a3cb1506d62702195c5950af10c7e08984ca863b11947db846086370c6c624866d16dd0c6e3358669168d0c66910831796de0c4e3308c9c860f1aec70543038dea165c38f430181120ae217fd3390daa34fa17dc5ef04810be62bf8dae85ef0f3c2ae42f58dca160438642f3869a13620e7c20d0a721dda097c1cd0396073c097803101ca104429841958f861f143fd8779101613640ca85b924110bbe26d81e705dd0bc637983bb0462104215ac2b510890bbe26d80ed0aa207d411383bb09f90bb629b84d883f307e499b42a5839a04bc01882a4845b08b40e581ff1a750a9637d822d0396073c0728201246e07fc152841085d7491401a85ef11e50ba637086cc85b7160407c42d98b3e4e2a098c16902610b5679b8eea859f1a7424d42cb8376134449192ec81f306ec07c42c982763442163d28d061a077a15bc0d9248a0ada162c55526b50af67df8058856f1bec808938c80b7016c09d89f0856b1fe426c42b1856204d452b42b193f204ec4c840af8a9a02bc44f42af8cba2812153c73d1b5a3ac423442a58c360d9a148c4e30b4e4db46be826f051615d424682131d2e36aa146c593233d05de27181770ae90a2e27185a71afa1bcc49e427584ea09ba144c1b50afe427c85e8fda850b) (ReplayFast.packedGroup 6 0x136c2a682d88b47178c60d458f840e16ca2c6cf292422194a2c5c68d1ac114ae1cc852a8b131bec9474587809e06ba2c2c55100210b562f282d4896f12fc25b80e888ff17c409243a38dea0e8c23f4583931a27ac05489b88afb0e246b443d386ee285a08dd28d02350f261e4866107a515ce26d85308ae3412424585588adf0dd456e456d847e19522b4c1ad0362012c7b944c5898a433408983ae8acb156c85645639b6a4b94824455989ba410a2a5c4e30b5248da1bcc0d101aa16ca00bc6fd1e7a0de400b89a08a8b137436d43c7878e116229cc37515dd14ae0b0835c86a71b641a985308a0b141427f84fd07be089a282c4df078e089c1f38504818f11840638464832712ec0c993208a534ca427f450389ba140a090c121039914961bb8a148a47236424990b88a3f164c8d3451b864e0eba28bc37713e9057619c815c8a0746f487c450186ea2baa278c377141d13ae1c48e1c89d30f3c1c044e586da47e207bc38b252e16040dd80f6896712cc204c36d08122e620b1c4db02c5135e2a6867e82c7227c2a681628993088469e435b8b260d6a235c38b1ec21efc7ed857f25da06d482442698d361a74074406b80d63f24134407580ea0e741cf868b095e0e9c23544bd9e1e0b4a134c269096730843358b3489631a2c08784af865a3f52256c36b13c9128e37a88d9015a16b41ed8450894312241d7406780ea019c38d449f864e0c84074449da42e1c7224dcc2122de304a0d1c5a7034512662d780e8891f0dac54644898736010421944838b461aac390447f8b461c7a23ec41906c511e68e08cf688ef3ebc15c410f83e6043a23ac22301d10f7608280b6801300241ee43b580120ed21ddc00907750e16004838485df002417742eb80120baa0f2c00903c9078e00481e2844f002411342b780120ada003c009000d05460048150833700240cd417f801205fa239c009233901c60048070821f002408744718012414205fc009017d11b6004938c88d700246a044598012497222ac0091a05114e0048de088a30024998444b8012361a21dc009260910ce004929a8863002494f442f80124a92216c00919a1108e0048d9e883f0024942441d80123f8220cc0092489105600490c488170024740440780121d6a202c0090add10060048ef887b700247e640e9801203a201ac00900690f1e0048f5e86df0f6c4ec43658cd6198c599420f8b2e34ca0a2c59725aa112c2bc406b828a083c035428ba11e474405b42758cd636f2107c5a71206068e379826b0515051603581450346053c2d3894d26da09bc95386050d55068e03585a7028a01ac27182752335051603581a3028a083c0a78364841f01ac2d3820f06dd05160d18663028a2ff21b7c8d903ad083e33181a380d630841b68291173103ee00486f101f6361a035c1a304fa01ac31c81f906de0f1c0d1827d00d6083c0fcc00903f1083e31c820f172a0da4558420f841e10041b4863906d61c0c4cc4401880228fa107c725041d10065cb81cf0e0627121e3c00904fa01ac31c81a315460da45c381f9818a0e6c85c92150d2e1ae435d8913075e07e43ad427189a204e413891b880d709f40358c09001224841bb836d06ea276c5c98405155d01ae00481a304fa01ac20083c703e6101c29b8933021e12fc19686c10d1619846154407801210040f98929021e12fc19686c10d16198460a4401801214cc39284a080d701ac606866b165101ae200806b04d309f4134836d081203141b842699256101a035cc21166a01ac1278268881319ac581440780120ddc1b6837513be2e6455a840586524cc2200cbd90cd62c621fec37706da27121dfc31d0166007c7cd43718cd6197459841379b8204dc3bd42f38bd24a5213ed2f3183e19ac599426985e60562107c0090aa612820d1c1a304fa083c1348bfb0cba2fda1b7caaf17261c0c1b789da84d309f40d1820f0cd209a2107c6eb0d1601d48cd806780ce0c2411f820f25f9019e3a280671b8509f60d1837117ea2ffc5eb8bf317ee13441df8691120609f485c857f17f62e442ed86e307f90efe5fb83bf0cba2fea1dfcbff17f21b845fb85d909a203145c883bf0afe0ff64848a48877f1a2c879427d91321a4437885e904fa4c7a1b8c66906910d9632e8c2a869319b4596427d9efa083c317934684d3197c60e420f8da249841df8e92834705145fe8667164905163328669183d04ce1f589490a05038605c84c900a606aa06fc43f001e19542f4901681bb10fc65e8578819f30249158c2080db00243a4406ba6b23022034c5511b6d019e2f692c880ab383493d88a2804f1a6447b4025887e34cc2bc84eb038d008e02a8fc480430f7c27e401786ee2bb2004c0171ae2002200bc06d001209a42bf802101c2033c0358069004e008c00b80670c72132c7238703080e05241f9802508460dc40ba887310d621fc1ec833f0dd101b6004863700cf0024134857f083100964ac886e8043002400b8025083e18dc1304009802e008c010814301ba0084036806b00d20ddc4788e7f03be22ec37d80090a6614b2004c06b00d2019c1ae838900120ca4010806d085a1be4312866f20d90376010888b001201ac03488b107560d744ad406781ba0086218842f0042037c033820f21b223d473f8407071224944a54067885e008406f800900d601a40338023002e)) (q (ReplayFast.packedGroup 6 0x2c4c3368ba4901b199c3318a7e901729cc3308aa68feb1fd4542866d1585200e5a7866d0cc23e7461e448381c603941cf848290031cb45a3866517011fee5ae866516751fd6333866514ed1fce0f58f74841f1e6c10746a9837604da210cd2308421aa23f8c4e322f91fbe86b865d21d90f5e95386aa819f0f5c06747ed8ed2039c39d47eb84ee09ec3b443b5876a00d23f3c6570ca21a847ba47e39aea378c00047e1a2fe17423efc01f003a1a8434f82cd088e195a3eec6530caa17b422347d9839607fc100871e8fa72c8451e81bb16bd1cb6336866718a5129e253872c8f9b00643e647d1816604143dd43cd80e2194a1dac3b507991e1e3c382748f9f4e443be47cd805a0fcc949407b80da01ec01a4301860203a2184c3110612194a3d2c0ef0f491f2e37d85932252084c45147c7892605ea3e2c66b16251d863b086630cd62c7a3b0cb1d0cce2f92107cc850cce2d8a033c68b00cd03762cb820f01ba46aa3acc7590ec11f0e334866b16791eee92383908f4f462c628477d989619b45b845478a822cf224dc49b0a8e1df23d2c06d0a891e8e4a6843f02f50ffe2bf866f07fd1e7e1fb8eef0ca105ce053817319711d6e3ad8b810cc62dba3cec66d149d11ce10f859b00e211ca3c6c3f70efe00cc3c6436f93b60dbc4ef479b8cd6198c5b347598eb2198c4dc447188d2119c7ca810d08e11e66331866b14751e4e2f187688f230454074478f8bda01ee03d843c8f1b17b43bd478ba6aa4d4c8754787863614ec1a4c78b0cd219ac59c427584ea0d245fb43cd888a0f321ebc3d70f0e31923c5cb4d0cda30d23c4c445076a4dc22a4c54911c2236a185c657061619423c3c3d507b231221ebc3d707b230ea254cc4309511e16335939285030a043328669141d05f665c817d014d1e0e8e085588f0318e42b0477f882207041fb80e70ad91df6508916f14051dee92786508ef3108c92780128ecf00c43b347718c1e194a3b7c6f30d3e487a3b6c6670cc626e458e8b4d16ae2d8c0e78a368ed7085447d80348ed30b340014767888a4dc221ec43d0cad1d96337870a85bf110c16f47638ec6199c3328663167d1d8e3b18b6d0cda311a3b1c6690cd62d123b0c759137d1d7e0018b6a8eb7199c3358ca08eb3199c3358a0e8eaf12ac5d2475598b20f5461f475387ae0f6459c47518cda266a3a5cad115562b9c4d48adb039e28ba3a4cac90b022b1a2d4c5a902ed1d1e2fd863e863f1d0418f45278a4e0a8414d8ec8833306642984745918e0a6c30f45279a0a0a4c68941998332149a3a1c485098d1d0607380d5065d0a5614a88c6885710ac57b473987ee118a200c4010d81074e65d88c7082e35d4000873903a6375a39fc3f7038234e239dcd6102f51086210841b1e5d115e22b8e2d1c411ce66f584171bd91a8e21086a28e671ccc4d38541133d1cce2a3854315c912a66178bff09523062398c5e70bf91cb64f189d90952277214ac1b9052a187a393c60f0571129e3938a07094e27a2395c0cd01b20cba394c6e3075d1c9e25284ab13d91c8e0d5842322891c4e21186568e1b0a4c68b40038006194a32cc65917450c2e18582cc8e17194c32a80a500d90a7e14f8e891a0e0a6476f429f9df60a7c765470994fe19745414707844610b2376c9df0cd22762375c6eb052e0a6c69246eb9a2a0a8c77d46e99432199c4de46e381a6038c11246c396362cec5198b390eee26c235ac2a305420a6c76046ad9a0234142098cfe807300ec01c80008d5334742098d1e8157044c055442b958a10ac56c46a7894a314a182c3050d551a8e20b8e8e878b450c1e2435b8df615540b2835a878b0f14603445588aa1a4e20c88f28d1b00c40e3413f9b363cd469f813f0282115233fc65d0cbe2e8a1dfc5510cfd0a362aa8d3d09760a348cf821f077e10d2239c4730d811a1e26e926320911a16330865f13611a0e32789e286af197c53b405f86ae017c4fb468189b231ea24cc5b10931181632f8a3285ab178416a43538da60d4a161c6d505850b6616c86048cfb12ec23442318de608c233cc06b184506de26f9226813302640db419b8672066a05dc41b01750b0e1e582c28cef0ab49b5436786ce492a21dd36f08750a1614286630cb62efa1b3cb2706ce15045a545718ab21124072814d0ae119c61ec83d713cd19661ec8b9e878b1bf41e2464f8a76151c4fb45af837a16bc219464d844206ca323c20d0b8518961b68a428c4706cc08f81b08c3f373c6b68d811cc9187621681bc8407081c101852e8c37086c2cc46198c322c3432e8b108c3319843358bbe8c27198456046118b26058a1fcc3f9164a197c59843f98cc219b45fd437186e20fe20c8c19117dd181e1b68377139d18162cf81628a0b154428242bf857e02a46ce460388020eba300c4db0aea15ec2a285a910d113262ad84c88be31b7c385459d86da2a32108c2110b3a2444219451f8be2147c61445f18cb6199c59845d79c16451434f84468b6f175c2db45ef8dae05522f5c4e70b110e861d0869719dd0f1e1f183c689c313842e345dd8cce19945a045db937e19b44f6451f8cc22cca080c1012306147a2ebc65b0cce2dca2e9ca190cc226fa2e3c25704aa00d22dec0e301a20cba2dcca850cc22bd22dbcca70cc22dd22d6c37506ee40b21e3c5e107d60f1a1e2c541078916662cc85d085b3) (q (ReplayFast.packedGroup 6 0xf740c885e70732071c28e45e781c206441ae82130a3b309c1608604834f03845a19207057a03c40c88329065a0c947438287034e14360b281a884c717841e38263039112f6077826a87f703841fd44238442156c2b281650ad103c607080f107f7189c5a142d38ba2141c2ea41c9866e0722131c6f904c63ef41698f6b097a08f47b7851d269d0f4e19b828681e303840788b4286af1bec26d82650bde1802078c0f101c218d4115c22b058319844d140f183223c14078429f86ea0d5a135c4db0aa21bec0b2921282e3136c6c9852902e108ae1bb86848337227c0f884db0a9a05c60308589028503c6070819b01e1013e0b281af265a013c92d40f18dfa190437e819101c205c489782d3043e158407883a107360a4414383af06ba08240648f931b2e0a7c94c8993144629cc3bb8a7a81e3051c070912f05a61acc0c8834310a249b46cb8d8b146a212c0008e071c2e386c41480f104560a7483d8a7315020b040c5421fa25e059493486d7067217f41ca821f075e06a41cd81ac843f08741d49243050e48440739278835b3fe4401417181c205c40cdc635168505c60c881010bfa1b5c36786d502aa05a408085fd0d9e1b540c886d702aa0594080819101c225040a386fd0c8217f42f285e710a21eec049805d0a9200d2080c0e1168603840c8894102020af431a83cf0e6e49b408ec2210aaa05940d641018df604042c9826a81c306449b781ab0bc603841f183eb0d2503fe6c58fe707a503860d580e10bc618ac903863526de064408e80ff24fa0c9c0b886f502fd05c62f1927d0ed1047631586350356481c2f186830fd903fe37e80e1043e06440d585e30c6a18ac3cf8fbf240e138c8c485a50b4e05ec211804f0fd60ae2070c0e1043e06ac0c886fd01fe05c42998c01057a4b1207fc6fd0322087c0708533035630049038fbf057a1c8a070c1ab1f7e481c10f85e303221bf415e80e10e0e189c26186e901fe49f419783a71b9203447059349038e19bc307835d247e15dc0b2857f023903fe37c85e303564dbc07f856111da138c95f8869033615dc027850d0ef20bcc10e826881ff06ac32287231b5a1de437182cd1c16365c3078a350dd6386c7178e071c2e03fc1fd4779a6de4af41d781151f6a09a4705472383561c8c10e8e8725891c8e0d583af03663ed402787228e0f06ac15e821f1f7e481c1e785e326de064437e86410b1a03143bc83070ef6013c96092730e0e158414f929924da362c42287f906ee15744c147078a561c1c0d9826503511c1e866821d0e0d1f7e37d92051b511e261ba87f48e770dd44d2421f843e06ac0c885e307d64dbc1f186928e0f01c4360421f8bc606ac9b781910e0e18d4315821e8e0f064437e870703563efc3c486e88e0f03842f181ab26de44bc7df877b060e1de48899273009e0c0c1cb83a91f6a0e6470593a501d10c0e1d7808d2251087e10f839b06061a0a10fd2070fd6087c3f646e98bc6190490388130d361a746b082cd0cad193e327880e83d707ac16846058c0a28e2327c6670cca2c1230bc3752045184e3458e0a8c230dd41b68610832306441ba836d151e19b453843578c260d5c54146138cda184a308ca950a822a322a3c21b0e0d11ae36085d507620fbe1118070832318d40c843b9977215045cd419183222d0a129c3a90e41064637e83ef0322139431a864f0bc606ac0c892071f7e18d431583ef04a618445e588450ff20f3c40a86650cce1574519425383560f3c37e868309ca2f2c42287f90ff6193a0c8c3ef0c5618d40c882530a8e0fbc31a862b03220ee4129c2531796210c23586650cce46520c8c63507de06441dc854790ae19b43ef43b98cca199c2a38b24832318d40d583e30c2e178c315873b01ce000c1f78bcb108a1f0415d83b9101e1ba499381910fa90ee65e588431ec2199433385dd16762cf41dc8b488c2f178c42d8f4e87df18ac31a81ab07de3efc30b8789a252099c97881c68c2f06ac31a862b07de185c90387888c2f06ac7df92070bc61a0c308c33b0fe10fbe30b861107dd087e3b4821f0642013c15c47898bc61fb2243cf0f25fa37241d743ef87c6178c39d854d07de34e47b692c90b990fbe24384930b99085e10b821d1031087e7df92070f120fba10cc219043e01c242fca790cda2af242ece87021206b23fdc8150cce3e743fd446b8dd2203c2358c550cda2e0a42dc6d90da6178c1f885d7088e039c981485797fa15046204853902a199c33292ca8fbf2d9c2a08b328d0706ac2f192071f7e204c35087df059a1c8a327c36d101d14fe341864f0a7e301a3bcd2070ef1200e0b8924d1d0d1cde6c587371005214605b92470515200e4018b4f1f3a2cec32f8b5a87f30fe429d8b4e909f198456646858d0a26f2424c6bb0ced211e35c8f6d1a7121068ed8b110cce2f3241fc6690cd62c1241ec6690cd629da41dcbdd0cda2c72183cdc9060d20de53f866d157d204e7058d39059a039c6b046e990262c6c3328b1e8ba7174c32d86e8906b341468485bb19e520c635c803e905f49241b1482d8d32382a40cd36f103107061fb81c10ca920ae2a88da2903f28b456280a9150d2066350869f01d1205640a8c390cda2d4240ac6670cca2ce2409c66d0cce2f7a352c39d0d4908c60a786f309c6169c9b6871f06221aac118848d268920462149144901f) (ReplayFast.packedGroup 6 0x139627285688c3717ac19484bb234619bc7fe865d071237648f3460183763d1a272c4090c021bf417684e51b150bb6426881d108a201c3fc866b06da0bb2300c0410bd611ac1b6858888d70ca425d86c108d619bc10d85330bdf3d4c7fe45ed86da4d82204c36d0812162633187c48ad30db42b4440986da10242b4c5f30c3110262f584090be61bf421f931f0c7d10261b6840887ff3ff41ff8854881319ac2f58705065215a42f98409087e4c7c02082150dbe2c3c5808b0b06ee176419985411356362c422884d107220742679371070200bc00d850507e515a602084bb07de186c10d868f1139151e255864684231dbc1084529a34618fa27fc4bb0b1234f2011c43f0045126e97a84cc87df12ec30d8725095e1b0418e843707b5098e3eb82630f690bb65188b0b160e2c2429b82ed1e8e07446e2421b84360fba244c6a51eea4d2a23cc2771fd10f463458182870704ec15ac2b51b15004e00980ab06450c361ba836d151d0bf69218ff3050d0b761ba922481330dd456f40138156011c00980990ec509162a090ee802702ac0098484823b0db45c54117987e19b45b14013802602ac08b406b87364b1a009c0ab0ec6004c244804701560ca403586690bd60e6c46c8451075e15fc663893a822f18bc3b14099818a3112009c0130f85011e2f780ab0ec618bc08b80ab0132011c1bb842306da3c145d1411781561d8c317801301560264023811d022d07761bb89b8823b1bf424d811d0a820db47828b98823b1bf424d836d1e0a2eda08bc013015602640238d8b0cda10c44268b63103a2cb48ff91cb041a15fc2c089b916ae154423c40fd8a82102204cc30d008e02ac2f3862f1e0a17aa023c30d002602ac08e84ff0c5e1bf43c582750f9e0d24622883b1b161e34199884510861dd43d587c10ff23d84218813b0aba13d40ac8755008e0f541e884cf022e2cfc49b918905ba0b9c122857f07060e1c0ee8fc11a620bf407e809889ff02ac08e848586da2e8c3368b0c823b04740558600823b18bc0558669189a1bfc42287f90cd619a413a834914661d4c2ae4013823a1224009836f844205942aa856921590476244836f023a004a1b7c489002618bc155c1c5010d08ae111851a82bb19c41b7411d84421bec2aa811d25a2121402582ab045605740a540878442155408e92d10062021c0a544318f3a28da188c66322f1004e009830d81561d8a009c013015618bc191401380260c3434a8431132a088402083110d7a4a8c1ed431184420c42218c3290082151c188c431075d0c361868329002602ac27f8dd906220b141d244ff8bd6473a009c013061b02ac18644d78526032a191c3750a510c3637e863e80270ca400984df0e420ebc2e486c080270ca405584890442376436085ed0a66173c10383a5061a0c8c043860109fe135c7b680131889180637e87868bdb0ca46ec83890bda17be05587ce8bdb21542bf81c28bd70db441f44898156179a218c6950e320104244843119c1137e1c886c109721222237c5f30f4d0e3626e8766806300c42f5429985320e32161c48d058510f62f6843c8043137c01040098976002203acde900e90e36237838c859f039c1674195827606522f3c3770845171607684db2175158e10e83ae89ff137419486c10ac617143c184fe8ac741240a685628b9b28d4335890e8b171a348c24589875a11aa2b8c541239514a641e8836893b4dd44bb4423a72a1e146b343f983ea18547f443bb84121432182c0ef09ba37bc0f383c684c719bc47c421fa6de06ac2d185e683c715442e641c989b615441dd41c59e0a066a0c8c5e30cae162c705405b89ee3e7409c805b131503c636a85ee81c31274182872881571bf40c880e101e202ac1cd86f52172148c0e481e3038a14cc13181f50b9a188492141c58a6630040b28ff324864a3429681c522b1078e0c880ab21721aec31381c9032203c429980e10dfa078c0b886fd0322038407881c903c6189c29985cc83c7189c6008635043d07260c889410157108c078853301c2064437e83f9015614a443892830ae218040f181c889fb136c1f185890bcd072637d84db0b7a1d0490985b302d221b432085e10392103427e83eb006918060c883f901e214cc294862702e1179e1f583e308a914a607883f90a660644294862b0b9915c699f8db71bde0ef42b845cd89b634a40fa8f3707c613f2294c0e101e202ac1fc84230a66064429485bd0bcd14a60c883f9057b189c78240ab87f2108c07885330322180405581e38c5605c2055c0f10a66064415e872b01561d042e685d503c60eac1ae923f09fe14a47d842bd81e214cc15e46019e0a189c115442387f203c429980e10322108c300826390e2136c0b8826309f9180621183f901c218040c8460584364af2300c89f03e2135c0cd81430052098a211c3f901e214cc0708191257e108c2f3c1f504d6460c99f44239e0a18ac21143f981c20fe40784485844217542e78485098e043404d92e905711476092839487f706e447f88c723da187a078c3fb01e108ae8a4856502261d0a078c0e101e22d0a080c0ef04ca11b2078c0f102020ca4070822a857b0eb4983410183223c14078810103220e9c0d3c5fd25ae002a080c0e116861bf4080819101e2481c0d385611f7e0af4194832d064a0a1c28e83ab044a07dc1ae451d81c2))))) (q (q (q (ReplayFast.packedGroup 6 0x38c37d84db02d609dc94493370ed1012e080804b065218bc062878f0f1a01bc1cb83a9096e135423b8379223a0baa037c78f018a0ebc3718fa9044a101c08885b3095e47cc234864907ce1072025c1b705be0e9c37c827f0bd207b447986d9066e17a497e807b0ca601bc02580570e4d06de0db82df8be618ea0dbc6f904fe17a425a81b7075e0f9c3718fa9044a101c0888468820313746998d79040210fc188838d01ea053c2ac821310d2006c1ad8101056e0b7c1d484530bda47cc8498cd90bdf19ac4e045eda2a615b22cac39902d64b1a26ac0e900e2444c2b644d3801217cc07744b58bd20c9c24f8269244511de04280b102290cf613f91a904da4b1a181c22b067a03a424f827b075e0d7491f8303042600bc00d8577016609842e4847708d10cf62ca843703010c8606a8439096a0c7217dc321074e0ab4005876884ef0cdc13b82351e1e0bea195c4d10d9a3e7419e87fd104a17d2128c1bb1fd604d470191d6832f19ac47440158e0600240b7828f06860dec3db875d002a027c00c80a3005617cc331897b06524c4413088e9032e40640b280a6813718bc1fa4015802a013e027808704fe14ac37c81650aaa020404d42478b2a46341954015801205bc147834306f61ef402785ed0c720ca4228862f0bde13dc2ec866b06ce2c8451e8b3511ce23945c2833307b21b941e086cd04a2091c26984d5002917be31c866b16a517b600487030b9f17cc3ad455b8cd62d4227bc66b16ed12a609d913e88f310fc1f844738376065445444239dca3ba420d86ac809f013c04ec55b0139013e02780f981f23c12034c4b700d2491c2944069896e03a488a831c809f0ba4034804f04fe14ac135440d895232443538c2e82ff19ac3e940f988b207d42068226809f116426d8551105600c402740ef8ec618e418d406b9a6610fc2394009801201ac33587a080d70024035866b01dd01962a8806504d503be1ba88aa80d7002400c802b0be6098403580130e4a198c33588e280d701ac00485f3003200ac13087cd002501ae00480d701de0594782806b04d50026004866b074619ac32e80f9001217cc4a089c306ee108c3ac846b137903e600485f30cba19ac0bf80f913860ddc3ac80c5137905fe1bb847881f3362c42188450dbe002433583a30cba17cc1bb84230eb226f4194862f135a26ec4d785d90e5e133c07c817f136503e64d6878f136e362c426881d130a0ffc4da858101f24bd46e243ff9b16213440e83ff07020c441c483e7020111e64db8541135d0e8e1ba837713250d6e13f91a8801300241b7800908f200242f9806306b60e8c30d828d0bdd0e8e335866307464e441468b8286b70d6c00444798a66027611085cf215a059404092d11f3e02721d1c39b0a460e8c24f8dd881373d9c04d43b18b2a008c1d840098dfa00242f6866b09ee0d94544836708f113a61d586c0861f0f6c07486c1072e0c3c92144798cd611e41c1c37514f229ec1c18a2288f3362c426881d108a19ac32e85f304b6004c271837514f22a0c53e84e908f10d961cd81d907420bf2032c16521720e6c7f99243251a456499640098dfa19ac2f683670bda17cc04082e902c200241b285ef0652186c25b91a30cde425c3178ffd071234ec92183af06a60874032461b8cd219ac2f9834916760e0c51945ef8cd6198c3cc8b5d07062d421b2cd8b108a17cc174816101020d94194861b129a12dc07491a3043a19bc2f7461b8cd219ac2f98349164a1d4c23c43658cd6198c5a8836502ff0f6423c400985d219ac331800902fd0ba6040862082ff2d845918b8316aa0ccc31784d1166e2de41ec85d905d100260408459059a1bec33586630cba17cc0bf84e302c238fc5bf8b83001e10fc699800909471b5c063417f8dea128c85c839b16d61a8430d817e8937126c42a416181c614ac1cc8161257e09fc3ca928906521d7a310c39b11b2126430dc21d0a3517b62f980628bd710e42b644f78cd6198c1ba8a8483e31bec0f8889f02860ce40b4836304fe066a176c38912490a362aa82ed051911e641187f909e613dc363889a88b30cdc23c406380c63c14282833705063fa2031c4db0aa2059437d801300c643e20dbc4db183606dc22c413189ce04c22c4c1651c6e4b42024c0491e4a043423441af90ba06ba2c3c33706c514b69088f210d811396337860d212e456c7fe43f982ca15440fa863f07f2103419b84190392089c2c344b186ee1cea12fc02b0032097a0dbc143036d026e04d84b10a59103e04081650aa207d4694809b081e114a258c40f01d1125e27184e888e71f1c3284409848200d2184c5b3212e4d92103c20706120e9207ec36d01f90ec63179264862310fc99f40758de601d207ec0fd0bd617cc2c48619008212c207ec0fd0cd62c5a176c4bb1a7a467c1d88472850b156c2ea40fd86da0a1433582ed0be603f458542ed8cd60a1420485891b16210c7b08b09161616043eb91c31f8219bc24b91a2850b0db417685eb09ca17cc29982211a7a0c4414244e5862219744e6431186da0c42176c36d06220bb42f584e522e6265411091490ab634f42bf867322f1139618885f30c360a12188c5eb05da0c444ca82210ab634f42c443118bd60104235858885db0c4427282ed0bda14dc30b42ed88120c441768d8a862313942f58995062208842b4c5551a79) (ReplayFast.packedGroup 6 0x24414c801d1f6a08a20c2c147002a17cc12d802325d20074019809107e63364025827b054610840c2898884f71ab441a89dc830b10846fd813b13b5025e67982a31d3d01f676b82a319fd016e01c83af072e4af47e48147007a03143168645002a17cc12d8fdf0a661bbc03e805b09c60994981887902aa003c19888690196061466c8ff1053206e404b4185809609ea02dc03d0c5a031401c807d257a0ebc1cb84d501aa3f240a3878d0c8a00542f9825b1fbe14cc377874b054a16cc88e81850506016c1538ff1012206e400e8fb5012d0a0e35c84b70ada1f7499a848680b70054062874b257a03542d98185075e0e242f9825b0d820454337805b079e032c230878f0162432c3248419081106160a385f323aa3fd402591c9041a16042e68df480fb0ebc1c48fc9028e3f7c29986ef002a3ca401192e9012a0074017850709c60244385874b19b219bc025899d13320f6402d4039807a18b43c6803922020eac07140399fbe005480a85f304b600e4039803d1fbe18b43c686e31f5205e401c807d075209941ae417982f212dc1d480e280fb00547e4803d018a1d2c01c8fdf041218b43c685330d8219bc03e83a90505016e0c286c90d8a17d441088271ec21ffc388805b0e910a0e7d48fdf002a40543718fc90a6617cc1ae91ad01c614441988407030a0f3c23480ca830b051c2f9825b04f606143a4805b0ffa20942fa866b0bb22a0213dc99d0782260a03ec5f323aa3fd48e4807d037619ac53940399fbe005480a8fc9028e00f4316878d018a17cc12d86ef1e52008c04a801d005e00cc28384e322ae0fcc38586b9007208a40a3833f04d30a741508cca8073051c2f9825b0e9600e4114c5cd008900e60a385f323aa0cfc8e48581007107662128d08812b3fbc011407380e60252075c5f307da057421186ec812f0fb40658ecf1b22025c76b40a79d3a0a6c67940958d6a100c67c4073853a0a4c1508d0c8097093c1ad403d812a4cec7ef80950bd21bbc05380951fbe17a460d804b1f92051c00a85bd038e440473c831f0e8217fc2f98dc901be4d3434e860d04d203ac082803d024e077c6d5858f1af20fb413d83b4807b051c00a85f304b60d0c1ae8511007a06e43cc403d84b647547fa83fb0e8a32ec30f88c711fe08340ec847b045200f42ef80731ce1012e04a85e91fbe1bbc02580a7866e0a0c417404b9f92051c7ef80950bd2306c00a85f304b6012c1cb83991f6a071c06f934d0d36183409381df1b56163c6bc84c307da0ed413d8ff1202a0a640228a35014e0b5c0ba84a6808b00046fc8e011c0a37fc1a5804485330fb47fa87e309ae187a13dc5f307da096c02e840719b2129c0ae827b1dd1049e28591768097051c2f485ff002a17cc12d8533075e082437190151f520b3489d86530cae1834307842901c60d742038265009617346fd8cc51c02381414c8df68097051c32285f304b6475419f804b024e01741e7835b06e617cc8ea874b14f220248e4435b849a264a093c64500f61c4c02586c323c219940938e2284f717cc12d84a7049e149c4c940df8bd21dc204ac015012902861d386530cee002a025c24b196d008e14392670e51005600485f3002a008c00c80290096223448d88a7028604d404f8019014600ac050931111d209840dc8df91b9a0d2c1bf83ab1bf9012e2f980230c72259c01180a50146012c1cd81572512195a025c0230c72036c31880d9014a028c35786548047005402580df0c72002401181f1056108ae51e81351381008e06f8639001217cc18c80df0c72002400a804b12820ca430285f30c5e08ac1ad8389072e135433580ef09820e445c28b770f1e13fc3378ebf0a6621643d5815903e209ec0118b5e86b718e43358b20865728f47f28b5e84f7093c9178b85166a2d4c2ec86e507b20caa115c62f0f1a0ca4302822b075e01c426a86c104f6172c2e4924085f706ec45440df81be05fe00485ce81bf35c4025c00901be012c31c922081bf012c2f98b6a8097012c00a800901be18e42f98147056205fc067cc010ac2033a0bfc6390c5e1584018817f09c608542d482eb838e35e20bfc63918020ac40a385610c5e00c40e68ddf0c7205fa0dfc4a71dd1037e0258015001206fc17d82b109c6051c37d82eb087e34cc10093712612037a100cd791a66084c100886906c10bee2f98009037e18c427186fb04ee0bec077431189c61bec13b8fdf0c620a440fb86e30ed2099494442fb9fbe138c1488d330f4609949448fb501bd06fe00481bf0b9d0bae6008561081a130c71741bf809600540df40bb9c3e388c66683b7017506fe7ef85330be61d643cd8799041a06fa16fc73d08e10ab61f98f6d08ed07de31883af05f60ab419b91ac837f17cc331866b0eb21e643b0855b0eee2d7201cce311c56335c71383b3007202ea067c0cf037d012e7e4804a83db3a44745841719e107667598ea51cea44f4754418d880e244a0c2ce09030e3422037c18d030a335a025c04b002a00242f9806f065211bc0db839b0a4623641d081d9075e07ec20284070346244a0dbc32902020e5c1cc862f00d1040626d819d06520ebc3718fa90c5e01a420881fb246d01be025800900dd038685c839b0a460382037c5f30fdd012e00a800909a6012c1cc859500de0ca495e878d01c707ec0fb928d246d01be02585950732)) (q (ReplayFast.packedGroup 6 0x244132887919b2000c4dc86611419002e005802281231d643b6820f0ec231dc53081cf18c5002e154863707521b8c005835d1eea055c3af4085a4ce0d5400e802f196901be0538293054233d201bc0eb05420a7469340239fbe008c31c8037073623641d08511023500de381803680870764212870c807b02145324037804618cc31c8fdf0012153c0a38045006e01741d383250d7e1aec73c811b0a2205ac132851507b6010c2148494806f002401186331fbe00dc2a7890f028e18e4049803d00db09a413d404595ba0dcc50140438a22243c021806f06e62bbc2c08ad28087284c02189f4807b2ba43308a7e806f1bbc01186330c723f7c004878d0a9e051c487803d07520e9c01b84e304ca4bf404a80f102aa194c007826d0d720fb40228cd900e6268201bc0230c6600247ef854f121e00f41d38399072e135406a83a9028e1bbc31c82a506f20a0c01b86d50db2142c1b18f290b1a195c00e84290122336450989f51406010e4ef913913f500de011863300123f7c2a7890f007a0e9c36086ef0f1a44741d481470c8a18e497e80950a6245dc1a8806d058600dc063804307da025c022cff10532011204bc3ed00e6032c05d403d9fbe153c0a386450c6618e4377803d00ba1aec050403d9fbe1bbc00483af0dc63ea480a834b0236025c2858073260632dc53f4023804600f43818109873642e437780e10d42055c08d403d8e063f7c01188d90c6e0e6c85c86ef001203843508fc9052212642838511064e146c081810926061db45b6817d141d008e381802302ea00f40cb83a71fbe153c0a3863d0dde07dc07885fd1b5a07e666c85d283ef0d540fb82a7168507de03981a78b72199c32d8a82832f3f7c01181750c7a00f41d781a70bee065c377924906c1065e5a1817f87c20fa420c403d804605d47ef805d0dc60ea480a811b012e0994039803d0fe905d60118fdf0dde18f42f180e302d20e5c09380030ed21e542c341698dde0ebc3a08f7f014319dc050923f090d038e7ef86ef0dc60ea408d80030ed2142c78740238e06008a042c13b18cd008e31b802316d501be0378df4807b3ea489d8039807a244a011c6370dfa03bc3c7877f00463f7c2a781470f1e18dc377839707520e9c01c80851146405c0bf40858eb2336439e82df22563ebc156846480730e9c1cb8fdf02d20d441aa9249057201b416f80851f5d008e7ef854f028e18dc004890f0c8a0a3c0fb83110dc63ea41d680e3041e03a4203810905721e5465b8b4d146e26e458e81cf16ad00567d4913b213900260048023032e00e40ba801506dd06162de92be807300e40ba8023002a00240c281878cd62da20c2c365030a48b42f9866b06320c6c51e8b8516422d4c0bc818702b22ddc3d787a90f6217643728825100a1cbc40e85f50c02133c1e784ef07022d7a0dfca69027631aa0c3d31f1e2a1a2421c8795095e14ac2059242830b17cc1fc417f9a1e10fc36a86cf090e19520bccb53027628f20bac015004600240ba83730bdd05d63358a8682e70dcc50e415d86e6279203ec373141100e60bf80238e0635c401180191f9205742f9801504be033481980d9014a027c01680a300560fcc01c862d050e01cc35d86bf0caa118c622403980463d1401180a50be63f2400c802d07e6027c06680db0996118c00a863d1fbe00a40a4815d04be40cc06b872b00e6183c3048615217216cc126835300fa09ec924803882bb008c00a8865115e3f7c29985f31f9222e409c88b507b209cc3d988aa804735c401140f38dde0d841af86092491008e3818022809712dc88a84628073061c0ba8cda804700e400a817306e617cc7ef82290072008c00a805d1f9218b473c825b0d7e05cc0258325055e03cc1d3811b8dde046c1ae40f38a22025c0ec85270b76029a04bc005050d01f62f983ed02ba06fa025c1470be647547fa804b04960a841068a351985017637786e31f5244041d582e50b7a0d841ae862d07a5008e01c80150be6096c7ef86ef00ba4af41d7839b072e08a431680931f92051c0bc80f300e6025c01192e9069e025472f801d006608ec289850707e6061403e84b702b905e600a81738be619ac384409381263ac492640f3828e17cc8ea8ff50096092c14e820d146a379a075cee10546342202ec039002a17cc12d8fdf0dc640547d482d1045218b47e48147069603cc039805d00460074019800507e611b4208839b07321ac41128111095e01140758173146903ce00a86e31f5208a431680391f920d2c16885f304b61c2414d817901e61ac414881f88697455c203801d050e016a0bcc5f3002a3f7c01c82291f921c2431686e305a23ea412d86ef053603cc25786c1044a05e402d8509012903ce1f680cb1dae03cc6c8429b828e0cfc000834b05c2384a13dcdfb05463312114c5f300722daa02ec14704960a741508a35199500f68ab80c90206007c227831c807300f431680150be6096c7e4814700720c9435d8e790cee15b402d83db087211041ee83ed00ba0e9c20c91ac80b70e640b5835c807300e47e48147007a18b43c680150be6096c7ef86ef257a0ebc1cb805b04f6138c1329303012a21e40aa8073001e21a47f88dad1d620a64114427b80b600e495e803d075e0e5c26a80d51f92051c316878d018a00542f9825b0dde0a942d98283030a01cc1538ff11b5a) (q (ReplayFast.packedGroup 6 0x594078812f0b461e3c0ab873f072a48f426786d9251a077c9348389073208dc4198731079a382c8a283cf043a19bc214845d02ea2164387817d970a008c53741758ff2201c279856718ad05ae2b082b1028e38ca0abc5e3051e055c02f8f330a563c4421c829707b63d020abcef1053a0a4c7a088491e210116035837301c6002c07c828f057a01141b980f30cda27ba022c4db0df60f942c28011033a39243138a01144226444eb9291212a04842c081bb03da1444078804502a905362f18ffb1e66017c223852b01ce0354093cf75079903e6004800b00d60a3c63c80eb194a0dcc07c8c650f162f9c53180a18276028207cc009237e34a4135837903f61622071c00b00ca01ac1478caf02e631fc0718c6d0a6a2fb46368a6b21ee028668d860080d7028414880a1001600240358a8715da1bec271866d158a2a1c0a680cf8bc611e2035c0a1019e18d400580cf0c56477c27185e300d62002077cf6b0c96164492c40cf8016002406785330a861e2c6db80f91421033e093800b00120194650862f09c6002c18c878d019e152c6d780810b4a03a410e80890a1a410c21f80ee819f002c0048c65142204e42b0803109c61e340a3854b05d6033a093c065001600246508b6f001218bc7828a110df632948c084dd14c605c410682650cda228c624857f036e13ac10040a180ca002c050812715f62a1c062814d8cc22bda093c0a100ca002c0938635001601940938c7f0dea18ac5f68a6b05d2287407081cf0bc6168c6368f4f09b60cdc099841507e1049e0048b6f1942002406283128143019400580a115f62a1c0048aed145a2bfc56c8581024e053429a82bd159d053657f8ad90b020af4567813b0592136433084290fee2bdc69c931f1ec219bc8d98af0824f1ccc4d38feb041a04d440b87751fca2aa2050c06500160d0c050816f06f61ee43f4816b024e14d431a862b03c631b2093c00b00ca02841a1816f06f61ee43f4816b02ae002c03280a1068605bc1bd87b90fd205ac093814d0c6a1604535872d23be161463682c9085245141678459059905ae0048ca519420ca495f816b04d61e2a0b5c00918f232845318be703760ca495f81cb0b022dbc33080ef063218bc3c681f50102319425b84d50592464c35180890416254a050c00b00ca02840a6812702d618d450e8a6b18da073c5f6416b8c6a1cb48ef816987ca06742f185fd1836095c22a41578c6a32ba0a6c63518fd049e31a8b808143002463c8a11194a150c2c08be704a2298a032c0a106ea0192084cdef060a13f2071c18504d5019600580e30142002c0328109051e1acc40091df087e178c32086f909c60fc2032c00b01420a3c359811b00ca477c99d90b907361a8417e4065801601942558667170a2d4c1b38b5f09a216042df88170ff205e427a411b8cce03ce1b989c081bf137406f40658142002c03280bb01e5042614786b30c8503ce26e828f0d66002407586fb01be087c8ef406581420a3c35980f3030a0192079c0a1051e1acc005800909b603ac32085e103ce04cc1e382591d8903ae1b98a1081770bbc78240158c563c140b8853307ca392400a819d252225342a5849f029a0ebc17690488143028405d866714f902ee05080eb0d66083c3158377195a199c5b289b70bc60ba405d40eb8142002c071c66716d1037e8de8caa8197002403180168143028435980cb01be23642bf8fc30dc2199c0d3933b1501037e0658541014212ac359880d0cce1fd40d38a891b163f0442185811ec24aec53d40cb8142002c063c667150d029e3c780350b8e0fa40d540a18142029c31588d90afe002c0638fc30dc2199c1bb82e91375031e25588d90afe42e4337852307361acc333880123be2c8435080c70b7e205c40d87750e6a1adc18a83af0412085c89d81fb080e08ac232843f0655031e299802106cd029e050862b014212ac35980cb0a82199c0538b7b018e270a05dc45901021da2053c6670d66362c7e0884d0b0220742e18209014e16dc2ee80bb16b1029e6c5884b0e6a029c8a040cb814212ac359800b0cce477c4008b8516ee178c3d18b5f0b0201bc299801106cd031e22c80810f2502ee2f187a2814f19d41c48f510d6d008601082ff09c24ce2050c00b01421acc17480968143002c00480a704fe016c050845901020594921840f059a21e41c480bb00121e2c359875b25862daa053c0090142116404082cd014e3c143c540a7814e02ee3338b70814f1acc255875b16d61d8c3af8fc1087a070436a82f881431acc04bc75b06ee1d6204aca1306ee3292049c5e31a1d01be2df8e15226d017e117858c80bb13742f18545071a01160998418808728d4333805e80171c0c0054023849206e2005c009001618a4318862d008a008c04a890f028e096c0218ff1054e00041b98582808718b431886291fbe1bbc036805d074e0c7c07986d9090e010c06f8b6a808701bc293835d0b76144402140918bd21e543b84023901a2baa005c023001618e4319825a80171c0c005404d809a067c23e400b8126008c005825b0bf23f7c8458109012a051c04887db072e049c00181f88123096c2fd8109075e05a4857831f012102562a78fde8127008c005825b0bf617e408487c91f52038c89d809188d22d0a005cfdf0046422c004863705520acc00583af07361f6c1cb854f028e) (ReplayFast.packedGroup 6 0xf3c0258fe7108a1fe41ba925480970dd457940498046000c025829f0046000c02585410df600f402e80790062059436f862701e2020c10a841f11ba306c1f4857f072a17f402483bb0999020e04183750706202c3308ad7014228aa041c375109e0e0a03cc023057a00c202ec0090791012e04185a30bc600f400580030df6008c2a0805d072a189c3c6804b01563fec03c8035006d01e62fd8f330ac201e401f8831017a120470584e325fa1312025c6fb0196168c6c588450ff21e340259189099e1b6406792691a763fa400e83891e521d947fe40cfa53216b427a40cb89c6033a02ec5e30df6136c02e821f11e608d41f882bd1ff63e2c1838e492582111a041c02300060c8c00180090046032c04185411b16213440e88450ff200241ba8aa5145202842ae849715a5020e1ba8aca807b008c0328003010600f41ba81a681070dd457e403d80ca008c00184b1030a00f400485010f1201b60b286fb01223fa40ef9243066e033c1c48fb509ca382a01ec0030016190200ac45902ca178c3b487eb059e0b1c92183f70afa36ba001c03d0c6a00f4315802300ca00541bb8a1f08b202041668b7b0bc6000a00ac03d0df6008c2a0800b00da138c00a80ab04ae2d0c2f1841f088a0fc200ac4e30dbe18ac4a68015042a10442a59189093e038a036c02300ca00f4315806d01562d0c12a83770bc61da404085da80db019401185411b16213440e88431ec22114403803d0c56020c0b2845901023c140368c7b0b6e31a46e287d70cf60ad47a381d114cd01b63c7806c8107008c2a0808306ee174a041c0650046002c0b485a30ac2010c0a381cd06ee377c4ff898f0376275203ec43f26e100f603e862f01be0024011803d008e090c3be85411b1621141a484310f561fe4254403d81be002403e8329004615040058083007a2dc464c8c67012a3f9c04092bf108a198425b87ab0ff2327c89f91090f1a135417183cf01121082041c3290046150400586df0106138c4a6821508224624071c57f0935020e6c5884d103a210c7b083290012020c0b2845901024afc25b82cd234619bc3eb85f116ae0e243309289075e31d410e83cc81bf002403e83290df6008c2a0800b00c603fc421884d1ec2207404a80df008e140c04140df8012025407f884d103a210c7b084db06521bec0b8819d01060ffc4a68265020210442be857281070ddc4fd8a0b1b8a4bd417a407d8046150403280091946362c1bb8843141e3d840b2845901020b343b18b6b02c21e3c0368f67258e17a41c4800f09ca194a036c7690efe1b54944857d1b5501ae544866115f100c616083a28047002c0048023190e01946488b690df6020c036803115ca01ac03e816501e2306c1ca80350cc2323a041c00b0012189c643406d801631cc0048c8714be2da40188ae500fa09240f18c5f009a04ec26c834d072500c600580090c6a321a011c023052200c2035c4e30df604241ab8265232203c4099841e8063038c0a686270016038c0a6806b00460dcc06f828f009a1bec018816501e2306c1ca803501064774124828f0df605940788c1b072a138c0aa817f00da2374024857f035208242e088170cc21eac0df815917d5020e005806b051e008c071814d06e6037c01886fb02ca03c460d8395006a2e140bc8b7d16ee477437d828f09c605940aa833100da2374121857f06823f5c8da40358df6138c0b28155066e03c43c683f10b1a152c222844324860f6c20f839707521354041850c8063002c035828f01c60534011837301be013427186fb01e615841588147049200c4703866d1ff601e411a89ef19aa00d496682a300a611a435f8e1a81bf1bec005828f0176037c079821f01f105360358023001600245b7824901d6138c5f380bb18ca1e2c531833316de04ec33683c102b231241e787b1103a0e0418c40e3804601ac032800b001232840b98b8104922fb405d8c6d0a6a2e0487b866d04e6314c1e7800d23bd008e032806b0046038c1b9828f00160d9406280f301f3198450d40e3851e002c0b98085a1720e6c022d2431fe60e3a011c0e3001603e4035828f008a008c026c533180205440b2862705aa00c42fe8395035d008e035828f01c6002c07c804506e6013401191dd006f178c313814d006e44bc0d593010ef500de0a6878d225e463a011c06b0016038c07c804506e60a3c02681650c4e04bc01b802300da3fec2fd81570a563fa492181df08320e5c8c48053096e1ce2036c28f02ca1bec31380f10bfa06b41f4817f07c20adc23692691fd208141cc8085005e12dc10e83ab22ae0e5418786c100da12440bc833f19720b5c151841b1db1008e147812f02ca1bec31380f1045a168c3c7873f072a462436c928d03be49a41cc823710661cc41e69145043a1174011858102f9008e5af802314b504be313816506f2012c0978ffb02ce17ec7928f9b03523dc43e48462825f012c0b286fb01e217f40d683e902fe0f8415b846d1fd20e646c78085096e13a2026ca0113f228844c880a113ad012e2f1830903f64af4424805a806f1bec005828f02d6059409780371ff605440b385fb02ae14ac7f4924303be013420c8397231206a402984110756012a0abc833045e14b469d81a106a500de14786fb02ca03c42fe83e902fe0f840d6846d1fd200dc1d58084825f0a3c37d800b02d6)))) (q (q (ReplayFast.packedGroup 6 0x6ec0ac87ad0f2d00e60088187190d00d61b48bba8063211442188071ec2098a00dc0d31e050026017801b04c1000601880090072189c0008035001100e601880390002036c06c80d7019a24340b2870306de490c0ef839b007a114c02340098072000400488bf06ea1c0c4b54039807218ac01c809b000100e6155800100720004052802b00120594021839b11be4a24185866112c9010e00080090e0625ac4ab8963007a250c29b8fe7108a201c4b68957122a00a400c802b0a9222843b58601129d00f606b84bc80630004018803d0c52010c3158030807b000401e80450087010c1ba83731119011e0168029003200ac6d39188808b00040668019007a40cc06d80d900624dbc00486331ae21aac85c80cd01b6132c06c86ab01ae243400c80a3005601146d988c31196235445e88b519f619ec2558f2a808b0cbc12c8072808721941bb88ce807b00c400080398c6a00d69b7897480630024000888101b60334052809f005a00a400c837706e625ac45f86391ae23f24265894302920fcc231813908ae24e2011c3d7233500563f18cbb0826075473881d51e863772001c5811fb21362000c001000600541b74017a3421f4400d801f07d24bac990805b1f350056000804f000500060018941000200541d1803d0012000400a80170046000c02581470062189c02680608047005400083a30cce12c200ac001002a008c31a85e68047000c00a83290c0a000437e8009097618d4317809508d601a40738397060600e41d740158002000c0f880150ec6011c121862b0046214c29f402381fe21143d587f9102a010c89f4015802a000c8948213067a1f2a00ac0150002000c011862b009200d429d851e806b13b407f88450ff2010c34040238002002427880090cce077200ac003002a07c4315804918d100560008003001207c428b400180062504001804506de0002005c10b1d0d0006000800b0c4e011402e801480030114001836f00060114005819b028e019403580610df601743e58063028e0ac40118035016e0002031c32d09821eec16985d10bc60fc48c892c880c31bec25d8d3d23420b4c3e5859f0b3614440e583db085e03c403182a7075e1b6c1cb806124ca0cdc08a80b100f501ae001819b028e017415880450046002c111806d019200d4000c00106e601aa036c2230976013418e87cb2322113c1d6911280d728b40548ac480cb011402e864080c70ce4098406181d212e420085d080bb35c4001400b808a000c0048d7106de002a02dc3ef048e1aec93283ae809b12ec10d81a48097153400840458006011431a8d71100218ac6b891df0093250437d85e30b460c843f5878f014e05ec02d85c7066e480413b8241093e0ae4848845b01860b4a022c009000635c4531804516de0124194860500963124054862f1ae200245f38c2118ca298c04387cb142231e429e86a880972f9c1998c2114c6319409d8b6f051a28440a3862f0a7a1f2c63c81cb04e206ec6e982e1026d01266b8875a808b02740f84035806a270201ec37506ee1d4201ac9ef028e0ac405b83c31321008e0798a86802b003c08d8172801f031c57d400b81d62bb2001c00f0006002c00486fb006a0054630837726be0214011803d017601341ba8a75144e2abc55186610cda028455b8aad01962ac201ec00f000600d41bb935f010a002c001800f006a0ddc9af818500120054011851f0f1201b432040358016000c00786fb00122ae460c8b35184205740b28bdb007a0d9405d8c33009a302452680a11822189c0788c1b0cc20e5401a8c2a80470dd455d401586ea2ad2007c015001e000c0048635182500560078003182e199c595400f802a18d400740158046000c007800b002a1bd485c839b11b2148c31582e905224cdc2bf80e1093e178c2d186a110320ebc3ef810304121b6419b930307e2029c964801f00c210546008561099a010c3708359165d00560078635000600546188667166d0056007862b0046000c0058377008a278c78283c5002901160248045002a199c1b340158dbe1bfc4218f61002a147a024cf05008b199c4d7400f8046000c00580090cf20ddc4ef804506524afc5ec8a4b0df611640408063059a1e2c60180a106e209d4606843f001e12dc2514045800609f2011c03d0c6a008a01ec00b000600de59a8667185d008e005800300123082001c023000600f401b837514fa1984570403780ca008c001803d008a00242b7800b00920d9405d804d02ca178c2d186270f1a0e5404c80350dc200dc37f812f108a46243fc84cf0db2077c934805f0e620f3c279916480930dd41bb899e808b0dd4571403d807a18d4001803d0652008c005800916c60ddc5018451257e29746448063010231643c5813b1b16045c33082b5108a12dc6418c710ff20bdc7e2403d8006008c0328009190a0ddc50382e90c56322c6498f05078a3f9c4218f61002a32b46464003807a000c0118045018a0d94018404580060e6c85c803d0046019402284b0807b00f4001802300ca0e6c46c85230c5618d42bf82e9266e127c1d782090dba149201ec00300160e6c46c852305220ba499b849f075e1b8c2028097018a063462240038046000c024806b0092000c011803d24da002429c80bb001605942a085e30b46189c1ca878d006a00dc09791890db2077c934805f0e62) (q (ReplayFast.packedGroup 6 0x31e33389aa8187155c7c640bb80022e3c1b48aa880c3000403040af815e032a058ca2506da28b203fc02300ab015450e86671381015602985ef0c6a2842003c0070f45008e1b5800106e60154074816f00462a6431680c90c52198c54b405581d2008c00086390c6e18c45e386631779008e0748fc901d235c407480bb02de03bc0a380011bb6030c31c863700462ee43318bb6804705bc38080d9026a083402a802300fe038c40b86630eea2e2c7f28bb080ff2e345d681cf1765015605884c307da388c0708658804717fc01180550afe01fc06380dc80ff2f0403f8bc4818f0f643318b8d1626093c13940c382de03a46ed870101760364077813506e600045458a91152a036c0638633152e0f640618272818f17fc06480c70cca2a841188a8e818f17fc03f857f00a902ee06380ba81df0dcc0008a2501d2000431c86371482198c52140e980020ddc0b7805301d218d45e88667011903a60b7837700022f0c33580e881d704644aa40998ede1bcc22580990d42126204ac1fb012903a605a808c81c7150c2a340e18cca19a45e040dfa0060eba06ec66b160d036e5128a8b1522073c549407f895601ba03dc07b018e01fa06cc5430a7a026a06bc07301ab03544d0866b1325035606a80530c66032a06ac6671325033e33280ca819303244d240cd80020b7204bc111012d00866cd8020819703244d28703014a2bea064c36b00022a72062c00123f501ae03580370c6603143358a7480c700dc064828f06ea18cc03140c9806e00040648635151903261b6836b019226643818062819318d401b40c78c7200da062c00117320dac1b689df0e06308205fc0010c2d01962f18f332322111c07380d500c902ce6c283a4815f00041b48bd080d300045c4806906da2f8a034c70313a600041b58b88800f1b9c05780690446001a034c18318b602bc2cb80b301a224440d1802700d20512059c0b3015e1282059cc5b015e165c37386bd022602fc07d848301ba131a057c59701ca02bc62d8481030102be072859703021234129408d80020d1a045cd3f015501a62c5808a8093000403440178002005c024808d0c6a45d2054c36d1535005e04680170c6a197c000830c80c30184562408d8092005c31991dc80d32bdc1b48bce802f12ec03491a1002e4a8c2d08725085e01a48d080170d761c641d74087a3223e6a00bc04900d2189c00b80690976468402484350c4e119424585990e4a0f6c36087bb0c0501a631a82210c66014a02fc1a11ef2056a02ec5e50bf9014e03480a880934dbc02484bb00a601741d6805380a6178c024805f215e04142fe83e90165017e02491a10976178c8b5936f010e017c2cf80e880bf0cb4029c049234212ec2ea85e322d64dbc960863500a615542cf82a70f21014e02485e300a612ec2fe845d234245ac2ea865705a6143c9814053809212ec31a91a10baa17ec33e805324a6096202ec21b0d81012600085e3009217f4313863500be023435c8e0b1a7202bc3ed805c815f44a47ba874d21c902362f180490c6a17f4046874d04cd02362f1916b009218d42fe808d01ca3ccc7fd8446811b178c02485fd0c4e18d402f83d1074a017479940498c4e178c9b7808d108e45ac02481c502c6153416c859b08ea1752024c08d032217ec8978048811b17ec0579129225e3efc04681c7060e07fc1d740c3a62629c41278a96817b14140ce406982de01a205dc00106e62a3205bc2e7068101160008044816b000407e91ce816312943ab406986e600044ca8068815300044ca81e913a1027e34c86a5004e1bc404f40a78dfa1902018c4d100610296000917881470004303409f905a0bcc28c9302813b00cc00f8260813700045d4809d013631741b48ac90c6e198c62c409b80022ea404d809d86da317a04dc639013600045d4409b86d22b2201ac03515c902662d790f2812f172491d4095892603a2049c00101fa4732011c14f129a169c0114087887244cc69c4085810a00045e484f7192e0da431a8af0810b32a43338b7681070aec408856a810300048e7407d8002097203ccbd101fa2f02036c49f060100de000803706da01e4036403780fa00da03fc00107fa00042568b9c80fb0004036870300f618dc03e836b0cc6277a03ec663173101ee000807b06e6123a03dc001138a0da44cc40798cce2c0a036c06d185e00040eb406da41a00041b58b9a80d701ac031c00100c501ae1ba80010b39017602e80d52322111a02ec05d0bf218d40528ffb089a111c073806581ca049a031cb9d06d22ae202ed271035601343198d6101aa02d431a8e8703220394055805d0c4e012400e802f225e018c0b6814300ca01a69198a9e80cb01cc1d68cd9052a2642031cd6101aa02d47b6930107ee03b427d85c50ba2018c0308065006a3abc336805a80cb0da45ea406395ca207c92f8aff15b216046dc406186d22e9a02ec05d24e206ac6b0819101ce03946d2405d8c6a3fec3a691c5088d016e0a98b14809f08cc094404d80fe01341de83cb0bfa18d4027404d809a1122027cffb24fe0136905848d0e4101260778812808f3d8417a404380862f4421f80451786024c8a280ef005e138c03e40458cd62c52021c6b30086053c2f186b30f46138c6bc807d025a3b52021cbd10cc62f0a01ec333037600f40ca8429070e0aec8a2403d8276) (ReplayFast.packedGroup 6 0x1f201bc0fd000a0dd454b802b00260ca410a8037176e088425d91a107de0ec46ec40378652001407e8bc50dbe126a009c0fd000a00640148037009a002400991bb06da29045d580a11715013601582210aaa34f4027403781fa00ac01b84c90099013e07e804d8dfa0db4586866700f100de01580fd000a00a437e801901da154401b90ef06da2f148588078806f03f41228121008203f4002802906da2c345208bc517162edc16d81bb0b020e2433080931d362efc194838503c20c22015c0fd090900a60008029006e00ac3338b5e806f00ac33391b0805700dc01580fd245100de015802918f200a43358b5e805700a40158c7f00522ed41b4863515b100ae06e8635018500a66ed85530e06008c6ed854f002203543c0863713fe198c4fd40278aaa00da00ec3d9003301ec3818058802b008c4fa40098a76026a002c0010012001437e8011009a198405440098012001431a805c800b000400a80090036178c00c80230de6022c28e809f014e0014051836d018d00169b7809901a21a8434f821700da022413c81a9000a06ca00ac0230012178c00a86f30032022c28e809f0036029c0d580610fb24dbc37e871d0e361944705839d073e122c22d845d0f2a4bf41d4806d05a627cc2b08c27130d00660048019013e006c12a80a68033002400a8019013e1e3c00d936f0dfa139c2e38640803300543c78009013e4dbc2f186f30dfa1b6c19d804f0e9a049439f8db10422026495c8561043a02240414015802a018400480ab0fe61bcc2f187e70bae000424e40159686005431a8008802b002405591990de601843ec86fd1aee3fec00c8167003a189c00085fb03e6043c2088011012a02c403583a9002a04340e9401d80c2002405587f31ff6175c5a1401980c2002405587f31ff6175c00e8b42802703f48774009816a0024009862f0125004e00486fd0c860fd400986a516d6009c34c85eb091202442d8806c8027004c00080fd0012122405240098dfa18ec31f8009016a021c00086fd01fa0064076878a803303f408e8061065203f402080d707120db45d88bbd1fce210c3df82fb1481002605a800900560064014802d0082369c0fa814a80131bf431d863f016a0144057832901ae0e7c38c87170d8212dc009809d0012015c0f284db0295014637e863f016a18ec03090f30652236402080d7073e1a2c38a8695085a1ae410e8089022a4cf423f8051015a118417884f9033102b624e844e810f0ca41108dd909be1c5407040618b4e018404386f30e3e0e7c01280130012071c6be40a586da19fc5df408791b2010403080870026027400480a526f2112424690f2814b071c06880e5089611243689370810f3834043890304261bcc4514087a1e6021c3528230810f138c043839f030210dc355839f0aee21a4305408781821c7c35586d1014901860d185e104dd01761b6884080a7008c00880d4809b29c41b68a86803f0f8c02e401d89b6006c00f801d07ca326c31a863307d602e42fb86270e8e022c0f58060803f00742fb863507ca0f8c00d8053003e461c1d3804c803f007c67b405387ca0f8c3438545015a04b48f280f4803b189c0d1801b015e43fc00e869500a64a040008041021e03440438f31267a136c00d8695250218d431980b300ae32aa043c4b71f8d014e00e87150c6a025200fc7170129007600e90b9008218cc0578635003643fc379810f21e6136c2578087051632ac059401da17201043198635003a007c0e48052816702ac030c01100c1006e2f186130166006c95b861307d60f940268fb5005e08f467683a724e6412438b87a48037184c2f1801b01671fcc2fe401b802e4dbc31992b70c6a184c313874700363cec1968307225e10e421980948037116c00d9207059902be1ce86970379026e2a0809a8107048c0af40638f7e20140dd80830fa901660008063096501162c981c2808732945318c8701ee2f9a01fc55f1bb5004601f8375002100fe381803f06d20dcc0008633139619ac4d5403f86e600041b4870301910046000836906e62744008836900022c54057836900022c5402180da80230da40778ddb0002011401f837500b247e400880b280b30dd40778ddb0002038c147804501d200fc02c8b1501a6161405d807501b719845e740d39bb60004059cb15015f19b45d3405986ea03bc1478ddb0002036c057403f851e00fa022c28f01de00dc01fcddb012600040228bc2806f08846ed8017006e465c2cf859b01e219340d886230a4200fc05984c70b0a016465f8ec48167088400080d3022602cc1d7403f850a016401f40f1802e376c856810d1ff23c9476240ef8e06038c14783690aaa03a4000837506d20a3c2998551175e03bc04a8389171e11cc52240ef86d20dd414780bb80022f545d78a45014202ea074c001017e2eea071c3690002038c1ba8bb481c700040118703139101de03b890281c31c643f040dd80024762061c00106ea0db454940a58b564d8c3904095812a029406180af001e00041b480db8cce2c5206cc001256902961ba80c3014a00041b6866714e1030e04a805300020104061810e81af030c0f0861c80c328b454380610856012415f8aa881870cb42b14095804600047c690dd1fa6041c06186330d761a5c02083af04b6025480a821d01ad030e0118001018603541b480c9939e))) (q (ReplayFast.packedGroup 6 0x18c4029400980460014008863700121c0c3ac401180360012007c02314050036002803f0145002e044806e800b001c0028011012a0244009866d0c6a013a002c019002e0034007800b000a1974021866b00fe01e41b3807b003a007c98f80850bb21b94013802b0d9a133c01080290afe06d4000805b00b200940f7402b866a029a013c6e509a216047ce86cd23261fdc1be8046803f10a4404809e8033005c006800f0016001432e80430cd61f3425d807f00f21e3c0c9809f003e14cc01b8d3d00aa006410c8528803f1344002801d0cba010c00c80850bb21b9419986cc80331bdc78a802b03fa009c9814017801600143358064801f0024006c0930017002c007800d00861984009c0110c6a0132007c00f0016005c009805d00d2015c03285810032344426c866108521fdc021931f1a723d8466480848027003c0058635002e00cc0008011006a03dc025400f8016005c004805100f201ac033806d0cc2010c31a800d007a0924040400d8bc60032005c00b010e012404c807d008a01842f18333001a13440dd80630ee61ea405b81da80171acc0058663000a00ec333800f0b6a1acc04a8663000a196c02180a506ce01fc00980790106026c032807509a2018c3fb84d8802701dc037400f8cb6010c333808b0d66025403d808300fe01941088001011a028402c81c30afe0b2c04e400d805a004a005c011001d001e00f800d1f92001c0058005000202ac2a883bf01da117c22d8039099212fc020865d00864c7c1c293770ca2063c038820303c1001e00f800b1f92001c07680050cba010c79f8385005e154400084db002619ac0328059010601e407b80308073002c7e480928063159401c402f80163f240048092803f002c7e4809080173f2400585510061002e6c98fc90062002c2fd83be801702b405480ab0aa2136c00f8627228e1b4c31a83bf00020104113800b1f4e017c77783f701ce42cc11f91ee80173f2405680a90156154405783bf0c6a00bc0a080010a5e00240398fa50016037c04740738c4e06c41d68097216601ca056c0ad015f04fc05540a9823e000426d801f01520f9409f81ab24f6449409e900501ca409c23340a9815218d4056cfc9012902ae7e4803081533f24008802e80af015c09d805c814f000402c40a580f6022403e40a3804618dc31c87588143016c03c402f809e19b40264013813e0c2c0148013005e4baa00cc535003100a62bd8028813f10fc014409d8b2600a2016c4e300510036016800c806b000401a40898956006203bc57f0b02008203ac14f005100ee3158084806700440444009801218e400dcddb0aae014a004c01b0012010a00dc645003618d401d401b80ea006c019863e80eb010c0088661009900ce01986270c5a0242019c899074e1a443168627000a01dc3608033096e19ac03a4033873a2262006c03301790016002800c80ab001402a4035800a00d202dc00500b502160028084801f00140074039800a00e204dc00502f1026600290f6812b00144004093800a1d6a048c00506350236002808c811700146bd4089800a28b2043c00514d5020e0028a3c8103001457f407f800a2d4a03ec005170101ee0028b6880f300145c24075800a23a2036c00517e101ae0028c9480cf00146374065800a2c82030c00517d901760028be080b3001458a4057800a291a028c00514dd013e0028ac4809b0014543404b800a2a7a024c00518d9011600291de808700146278005007618d4024403b800a0c6201bc53d003100c6002807e80573c543448dc92149009e34484bb214a0eb41694021825600a2002c0010009004e2ba8028801b003400382210025003600680011786010c01484e306362f9c0068ca5071600842ba82890af5009685e92ec804310fc18b40138eb615a418d400d8eb60c5c004c6f3047201d40334007816a01fa002c025002618d402e800506da193a002c0090026012c002800706da00dc5e940078026001400485e3004a008c00c80070a6614ec1b689c7215a070c162843b040e3762003c0070dbe1bfc42287f906da18945d6855d02760f3c15a800d0051001e1b68667160e28c409d8007056a00a2003c5e30c56001a004c36d004e00940098019005614cc2a08009004219945d0402b8c9e00ac0098005004e00c401bc667162d00c62f18d8b10863d843338b07161600c495d80288057009c00980230c9e161406340278026178c01280a3000a0db491883b90dfe2c4c31580270b0a193a013c36d17a62ee45d6866d00622e943d18028804b0104008802722ea009432d80ca804b45d40128005019a1b7c37f884b10520044009862701b219ec0c58ffd068a19845384027804e009600980250c21009e013803700a600440098585061a00ac067403780220312015c0110026001401280bf004e033436f86ff109a2074029801901560c340328ffb0ae2217c2bf855102ed009e00280cd0dbe1bfc426881d10863d8442587e5108a1fe400985e30046004400c8027017e00c401484e31b3202ac186824307aa12948ff910909e6109c0c4803b0d960f043a74027802600960138052802703f40408013004a137401580ed077e0f7c1b680eb0c3100960098019004a0114004402586da004c07e802b161a0dd454b804d065200dc2bf8619087e00942bc81ff03c1013607e86fd0cce) (q (ReplayFast.packedGroup 2 0x4400b86370026000c00080231415000e00280170022003431b8089001d00060028017002200340038637121e000400a8ddb0f02196c00780051bb614cc001800b0afe008c5068021050100060028011002e18dc00080090cc6486200ac663000a001c00880170c6e005200bc7030009004e0028703000a) (ReplayFast.packedGroup 1 0x280010022003400380170c6e376c3c080030046283a001c005000e00446ed800d002e1e04000866b004626fa000c663000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h94 h96 h100 h107 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4881,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1777,(R Z5665 u100 100),Z1777,Z1777⟩,⟨Z2632,Z7088,Z2632,Z2632⟩⟩,⟨⟨Z166,Z4028,Z166,Z166⟩,⟨Z956,(R Z5068 u86 86),Z956,Z956⟩,⟨(R u71 Z2007 71),Z5836,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z7337,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R Z5208 u86 86) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),Z6799,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u116 Z3105 116),Z7605,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u28 Z556 28),Z4732,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1464,(R Z5310 u86 86),Z1464,Z1464⟩,⟨Z2404,Z6933,Z2404,Z2404⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z803 96),Z4903,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1831,(R Z5696 u100 100),Z1831,Z1831⟩,⟨Z2658,Z7146,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),Z5101,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2036,Z5860,Z2036,Z2036⟩,⟨Z2866,Z7405,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z418 65),(R Z4476 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1213 96),(R (R Z5233 u86 86) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2233 107),Z6833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7667,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z583,Z4762,Z583,Z583⟩,⟨Z1597,Z5457,Z1597,Z1597⟩,⟨Z2435,Z6986,Z2435,Z2435⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z4960 u78 78),Z859,Z859⟩,⟨Z1909,Z5735,Z1909,Z1909⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7207,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4170,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,Z5144,Z1038,Z1038⟩,⟨Z2076,Z6732,Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),Z7490,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z481,Z4560,Z481,Z481⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5263 u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2259,Z6874,Z2259,Z2259⟩,⟨Z3357,Z7727,Z3357,Z3357⟩⟩,⟨⟨Z620,(R Z4782 u86 86),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5496,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7041,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5044 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5773,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7286,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5174,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7519,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,Z4674,Z525,Z525⟩,⟨(R Z1390 u92 92),(R Z5291 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2294 u100 100),Z6901,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3425⟩,⟨⟨(R u7 Z707 7),(R Z4845 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R Z5549 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z7068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4887,Z758,Z758⟩,⟨(R Z1790 u43 43),(R Z5670 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2643 116),Z7092,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z184,Z4038,Z184,Z184⟩,⟨Z967,(R Z5072 u86 86),Z967,Z967⟩,⟨(R u71 Z2016 71),Z5842,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,Z7366,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5214 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2217 107),Z6803,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7618,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4739 u78 78) u100 100),Z561,Z561⟩,⟨Z1553,(R Z5424 u93 93),Z1553,Z1553⟩,⟨Z2417,Z6939,Z2417,Z2417⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4915 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5702 u100 100),Z1871,Z1871⟩,⟨(R u116 Z2694 116),Z7153,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z267,(R Z4118 u78 78),Z267,Z267⟩,⟨(R u116 Z1000 116),(R Z5113 u93 93),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,⟨Z2873,Z7431,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z427 65),(R Z4488 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),(R (R Z5250 u86 86) u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2237 107),Z6850,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3319,Z7677,Z3319,Z3319⟩⟩,⟨⟨(R Z593 u92 92),Z4767,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5466,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2440 107),Z7003,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z875 26),(R (R Z4991 u78 78) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1920,Z5741,Z1920,Z1920⟩,⟨Z2757,Z7222,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),Z4179,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,Z5150,Z1049,Z1049⟩,⟨Z2080,Z6736,Z2080,Z2080⟩,⟨(R u57 Z2946 57),Z7496,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4584,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u28 Z1349 28),(R Z5267 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2266 u43 43),Z6887,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3375,Z7783,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u78 78),Z4805,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7049,Z2489,Z2489⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3984 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R Z5052 u78 78),Z926,Z926⟩,⟨(R (R Z1976 u110 110) u118 118),Z5783,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7298,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4248 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5179,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4686,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5296 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6911,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),Z4852,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5576 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z7073,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,Z4892,Z780,Z780⟩,⟨(R Z1814 u100 100),(R Z5685 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),Z7106,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4050 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨(R u71 Z2022 71),Z5850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2856,Z7380,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),(R Z4384 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5218 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2222 107),Z6812,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3237 u61 61),Z7627,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4749 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1577 u32 32),(R Z5443 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2427 u43 43),Z6951,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4922 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5706 u100 100),Z1895,Z1895⟩,⟨(R u116 Z2701 116),Z7164,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z286,(R Z4142 u100 100),Z286,Z286⟩,⟨Z1008,(R Z5130 u100 100),Z1008,Z1008⟩,⟨Z2054,Z6713,Z2054,Z2054⟩,⟨Z2877,Z7457,Z2877,Z2877⟩⟩,⟨⟨Z436,(R Z4506 u100 100),Z436,Z436⟩,⟨Z1235,(R (R Z5254 u86 86) u100 100),Z1235,Z1235⟩,⟨(R u107 Z2241 107),Z6862,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,Z7706,Z3326,Z3326⟩⟩,⟨⟨(R Z597 u92 92),(R Z4773 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R u107 Z2446 107),Z7022,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z884 26),(R Z5013 u78 78),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),Z7258,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4186,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5156,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),Z6742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7506,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,Z4636,Z499,Z499⟩,⟨Z1379,(R Z5274 u86 86),Z1379,Z1379⟩,⟨(R u107 Z2272 107),Z6892,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4811,Z653,Z653⟩,⟨Z1714,Z5506,Z1714,Z1714⟩,⟨(R (R Z2504 u110 110) u128 128),Z7056,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨Z158,(R Z4004 u100 100),Z158,Z158⟩,⟨Z941,(R Z5058 u86 86),Z941,Z941⟩,⟨(R u7 Z1986 7),Z5817,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z7302,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5185,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6776,Z2151,Z2151⟩,⟨(R u121 Z3055 121),Z7561,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z547,Z4702,Z547,Z547⟩,⟨(R u28 Z1404 28),(R Z5302 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2336,Z6921,Z2336,Z2336⟩,Z3447⟩,⟨⟨(R u7 Z723 7),Z4860,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),(R Z5586 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,Z7077,Z2556,Z2556⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z791,Z4898,Z791,Z791⟩,⟨Z1823,(R Z5691 u100 100),Z1823,Z1823⟩,⟨Z2652,Z7122,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z5097,Z976,Z976⟩,⟨Z2031,Z5856,Z2031,Z2031⟩,⟨Z2862,Z7387,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R Z4414 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2226 107),Z6818,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3257,Z7660,Z3257,Z3257⟩⟩,⟨⟨Z576,(R Z4756 u100 100),Z576,Z576⟩,⟨(R u96 Z1585 96),(R Z5448 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2431,Z6965,Z2431,Z2431⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z4933 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z5714,Z1900,Z1900⟩,⟨(R u116 Z2710 116),Z7195,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4152,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1017 u92 92),(R Z5136 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2064,Z6719,Z2064,Z2064⟩,⟨(R u116 Z2910 116),Z7474,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u26 Z456 26),Z4532,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1277 121),(R Z5258 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z6869,Z2255,Z2255⟩,⟨Z3351,Z7718,Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z4778 u86 86),Z605,Z605⟩,⟨Z1680,Z5491,Z1680,Z1680⟩,⟨Z2461,Z7028,Z2461,Z2461⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5031 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R Z2771 u125 125),Z7267,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4196 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1080 54),Z5170,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2102 57),Z6749,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4654,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,(R Z5287 u86 86),Z1386,Z1386⟩,⟨Z2280,Z6896,Z2280,Z2280⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4838 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5526 u93 93) u100 100),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩,⟨⟨⟨Z162,Z4022,Z162,Z162⟩,⟨Z947,(R Z5063 u86 86),Z947,Z947⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,Z7309,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),Z4342,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5189,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6793,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z7582,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4722,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1414 28),(R Z5306 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6926,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3456⟩,⟨⟨(R u71 Z739 71),Z4866,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z5658 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2590 116),Z7083,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4883,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z5666 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2635 u52 52),Z7089,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z178,Z4030,Z178,Z178⟩,⟨Z958,(R Z5069 u86 86),Z958,Z958⟩,⟨(R u71 Z2010 71),Z5839,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2849,Z7347,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z362 71),Z4356,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5210 u86 86) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6800,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7606,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z557,(R Z4733 u78 78),Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5311 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2405,Z6934,Z2405,Z2405⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z804 96),(R (R Z4904 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1833,(R Z5697 u100 100),Z1833,Z1833⟩,⟨Z2659,Z7147,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5103 u93 93) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2038,Z5861,Z2038,Z2038⟩,⟨Z2868,Z7417,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z421 65),(R Z4484 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1215,(R (R Z5234 u86 86) u93 93),Z1215,Z1215⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3263 u125 125),Z7673,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z585,Z4764,Z585,Z585⟩,⟨Z1598,Z5458,Z1598,Z1598⟩,⟨Z2437,Z6987,Z2437,Z2437⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z4963 u78 78),Z864,Z864⟩,⟨Z1911,Z5736,Z1911,Z1911⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7209,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4172,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,Z5145,Z1044,Z1044⟩,⟨(R Z2077 u100 100),Z6733,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2940 57),Z7493,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4568,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1341,(R Z5264 u86 86),Z1341,Z1341⟩,⟨Z2260,Z6884,Z2260,Z2260⟩,⟨Z3359,Z7770,Z3359,Z3359⟩⟩,⟨⟨Z621,(R Z4783 u86 86),Z621,Z621⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7046,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5045 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1973 u118 118),Z5776,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7293,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4244 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),Z5175,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6759,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z7533,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4676,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1391 u92 92),(R Z5292 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2295,Z6903,Z2295,Z2295⟩,Z3427⟩,⟨⟨(R u7 Z710 7),(R Z4846 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5570 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z7069,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,Z4889,Z769,Z769⟩,⟨(R Z1791 u43 43),(R Z5671 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2644 116),Z7098,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z188,Z4042,Z188,Z188⟩,⟨Z968,(R Z5088 u93 93),Z968,Z968⟩,⟨(R u71 Z2018 71),Z5844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2853,Z7374,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z366 71),Z4366,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5215 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2219 107),Z6806,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7619,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4743 u78 78),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1566,(R Z5425 u93 93),Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z6940,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4917 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5703 u100 100),Z1879,Z1879⟩,⟨(R u116 Z2696 116),Z7155,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z268,(R Z4124 u86 86),Z268,Z268⟩,⟨Z1002,(R Z5114 u93 93),Z1002,Z1002⟩,⟨Z2047,Z5869,Z2047,Z2047⟩,⟨Z2874,Z7438,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R Z4492 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,(R (R Z5251 u86 86) u100 100),Z1227,Z1227⟩,⟨(R u107 Z2238 107),Z6856,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3321,Z7681,Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4769 u86 86),Z594,Z594⟩,⟨(R u96 Z1640 96),Z5467,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2441,Z7010,Z2441,Z2441⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,(R (R Z4996 u78 78) u100 100),Z877,Z877⟩,⟨Z1921,Z5742,Z1921,Z1921⟩,⟨Z2758,Z7227,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),Z4180,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,Z5151,Z1062,Z1062⟩,⟨(R Z2081 u100 100),Z6737,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2947 57),Z7497,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4586,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1358,(R Z5270 u86 86),Z1358,Z1358⟩,⟨(R Z2267 u43 43),Z6888,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3376,Z7784,Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4807,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z7053,Z2498,Z2498⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z5054 u78 78),Z935,Z935⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7299,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z334,(R Z4250 u86 86),Z334,Z334⟩,⟨(R u7 Z1132 7),Z5180,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6770,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7546,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4688,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5299 u86 86),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6918,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),Z4853,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5582 u93 93),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z7074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z782 u32 32),Z4893,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1819,(R Z5687 u100 100),Z1819,Z1819⟩,⟨(R u116 Z2648 116),Z7107,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4052 u78 78),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z972 28),Z5094,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2023 71),Z5851,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,Z7383,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),(R Z4396 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R Z5219 u86 86),Z1177,Z1177⟩,⟨(R u107 Z2223 107),Z6813,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3254,Z7637,Z3254,Z3254⟩⟩,⟨⟨(R u28 Z566 28),(R Z4751 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1578 u32 32),(R Z5444 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2428 107),Z6953,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4926 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z5707 u100 100),Z1897,Z1897⟩,⟨(R u116 Z2703 116),Z7167,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4143 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u116 Z1009 116),(R Z5131 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2055,Z6715,Z2055,Z2055⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4508 u100 100),Z440,Z440⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5255 u86 86) u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨Z3328,Z7707,Z3328,Z3328⟩⟩,⟨⟨(R Z598 u92 92),(R Z4774 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1663 1),Z5485,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,Z7023,Z2451,Z2451⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R Z5015 u78 78),Z887,Z887⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),Z7259,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4187,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5166,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),Z6743,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z7507,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4640,Z514,Z514⟩,⟨Z1381,(R Z5275 u86 86),Z1381,Z1381⟩,⟨(R u107 Z2274 107),Z6893,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3385,Z7791,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4819 u93 93),Z654,Z654⟩,⟨Z1717,Z5507,Z1717,Z1717⟩,⟨(R Z2505 u128 128),Z7057,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,⟨Z942,(R (R Z5059 u86 86) u93 93),Z942,Z942⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2827,Z7303,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z4332,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5186,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6779,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7567,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z548,Z4704,Z548,Z548⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5303 u86 86),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2339,Z6923,Z2339,Z2339⟩,Z3451⟩,⟨⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),(R Z5653 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z7078,Z2560,Z2560⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z794 96),Z4899,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1825,(R Z5692 u100 100),Z1825,Z1825⟩,⟨Z2655,Z7124,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z5098,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2032,Z5857,Z2032,Z2032⟩,⟨Z2863,Z7392,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R Z4416 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1204 u32 32),(R (R Z5224 u86 86) u93 93),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7661,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z577,Z4757,Z577,Z577⟩,⟨(R u96 Z1586 96),(R Z5451 u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u107 Z2432 107),Z6973,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R Z4934 u78 78) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7196,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4162,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5137 u100 100),Z1023,Z1023⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,⟨(R u116 Z2911 116),Z7475,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u26 Z459 26),Z4536,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5260 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z6870,Z2256,Z2256⟩,⟨Z3352,Z7719,Z3352,Z3352⟩⟩,⟨⟨Z609,(R Z4779 u86 86),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7037,Z2463,Z2463⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5034 u78 78),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1951,Z5770,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7273,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4212 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5171,Z1082,Z1082⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6750,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7516,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1387,(R Z5288 u86 86),Z1387,Z1387⟩,⟨Z2281,Z6897,Z2281,Z2281⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4839 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5530 u93 93) u100 100),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,⟨Z948,(R Z5065 u86 86),Z948,Z948⟩,⟨(R u7 Z1995 7),Z5832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z7314,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),Z4344,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5190,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6794,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7584,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z553,Z4724,Z553,Z553⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5307 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6927,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z740 71),Z4877,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1766,(R Z5659 u100 100),Z1766,Z1766⟩,⟨(R u116 Z2602 116),Z7084,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4885,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5668 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2640 116),Z7090,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z179,Z4032,Z179,Z179⟩,⟨Z964,(R Z5070 u86 86),Z964,Z964⟩,⟨(R u71 Z2012 71),Z5840,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,Z7363,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4358,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5211 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6801,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3211,Z7607,Z3211,Z3211⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4734 u78 78) u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5312 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2409,Z6937,Z2409,Z2409⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u78 78),(R Z4906 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1836,(R Z5698 u100 100),Z1836,Z1836⟩,⟨Z2665,Z7148,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4114 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,(R Z5109 u93 93),Z997,Z997⟩,⟨Z2041,Z5862,Z2041,Z2041⟩,⟨Z2869,Z7420,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z422 65),(R Z4486 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R (R Z5247 u86 86) u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2235 107),Z6835,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3317,Z7674,Z3317,Z3317⟩⟩,⟨⟨Z587,Z4765,Z587,Z587⟩,⟨(R Z1605 u93 93),Z5461,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2438 107),Z6988,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z869 26),(R Z4964 u78 78),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1914,Z5739,Z1914,Z1914⟩,⟨Z2719,Z7219,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z4176,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z5146,Z1046,Z1046⟩,⟨(R Z2078 u100 100),Z6734,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4570,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1346 28),(R Z5265 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z6885,Z2261,Z2261⟩,⟨Z3372,Z7776,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4801 u100 100),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z7047,Z2485,Z2485⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5046 u78 78),Z917,Z917⟩,⟨(R (R Z1974 u110 110) u118 118),Z5777,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7294,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4245 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),Z5176,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6760,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z7539,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4680,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1392 u92 92),(R Z5294 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2310,Z6905,Z2310,Z2310⟩,Z3428⟩,⟨⟨(R u7 Z713 7),(R Z4847 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5574 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7070,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,Z4890,Z771,Z771⟩,⟨(R u107 Z1805 107),(R Z5681 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2645 116),Z7101,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z189 u100 100),Z4044,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z969,(R Z5090 u100 100),Z969,Z969⟩,⟨(R u71 Z2019 71),Z5847,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,Z7377,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4376 u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5216 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2220 107),Z6807,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7620,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4745 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1574 u32 32),(R Z5428 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2425,Z6941,Z2425,Z2425⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4919 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5704 u100 100),Z1893,Z1893⟩,⟨(R u116 Z2697 116),Z7158,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z269,Z4130,Z269,Z269⟩,⟨(R u116 Z1003 116),(R Z5127 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2052,Z5870,Z2052,Z2052⟩,⟨Z2875,Z7455,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z430 65),(R Z4494 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1228 96),(R (R Z5252 u86 86) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2239 107),Z6858,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3322,Z7699,Z3322,Z3322⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4770 u86 86) u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5470,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2443,Z7011,Z2443,Z2443⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z879 26),(R (R Z5000 u78 78) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1922,Z5746,Z1922,Z1922⟩,⟨Z2761,Z7232,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),Z4182,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5153,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2082 u100 100),Z6740,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7498,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4624,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1367,(R Z5271 u86 86),Z1367,Z1367⟩,⟨(R u107 Z2269 107),Z6889,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3378,Z7786,Z3378,Z3378⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4809,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1706,Z5503,Z1706,Z1706⟩,⟨(R (R Z2501 u110 110) u128 128),Z7054,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z5055 u78 78),Z938,Z938⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7300,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4316 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5181,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6773,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7552,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z540,Z4692,Z540,Z540⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5300 u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2332,Z6919,Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u7 Z720 7),Z4856,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),(R Z5584 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),Z7075,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u32 32),Z4895,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1820,(R Z5689 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z7112,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z194,(R (R Z4056 u78 78) u86 86),Z194,Z194⟩,⟨Z973,Z5095,Z973,Z973⟩,⟨Z2024,Z5852,Z2024,Z2024⟩,⟨Z2859,Z7384,Z2859,Z2859⟩⟩,⟨⟨Z386,(R Z4400 u93 93),Z386,Z386⟩,⟨Z1182,(R Z5220 u86 86),Z1182,Z1182⟩,⟨(R u107 Z2224 107),Z6814,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3255,Z7639,Z3255,Z3255⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨Z1579,(R Z5446 u100 100),Z1579,Z1579⟩,⟨Z2429,Z6954,Z2429,Z2429⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4927 u78 78) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z5711,Z1898,Z1898⟩,⟨(R u116 Z2705 116),Z7173,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4144 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u116 Z1012 116),(R Z5132 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2058,Z6716,Z2058,Z2058⟩,⟨Z2888,Z7462,Z2888,Z2888⟩⟩,⟨⟨(R u26 Z452 26),(R Z4510 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 Z1248 57),(R (R Z5256 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6864,Z2253,Z2253⟩,⟨Z3335,Z7712,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4776 u86 86),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z7024,Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R Z5018 u78 78),Z894,Z894⟩,⟨Z1928,Z5751,Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),Z7260,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4188,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5167,Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z6744,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7508,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4644,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R Z5276 u86 86),Z1384,Z1384⟩,⟨(R u107 Z2275 107),Z6894,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4823 u93 93),Z657,Z657⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨(R (R Z2506 u110 110) u128 128),Z7059,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3627⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,⟨Z943,(R (R Z5061 u86 86) u100 100),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z7304,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4338,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5187,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6780,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z7570,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4712,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5304 u86 86),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6924,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3452⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z5655 u100 100),Z1763,Z1763⟩,⟨(R (R Z2584 u52 52) u58 58),Z7079,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z801 96),Z4901,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1827,(R Z5694 u100 100),Z1827,Z1827⟩,⟨Z2656,Z7139,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4082 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),Z5099,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2033,Z5858,Z2033,Z2033⟩,⟨Z2864,Z7398,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R Z4469 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R (R Z5229 u86 86) u93 93),Z1205,Z1205⟩,⟨(R u107 Z2230 107),Z6831,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7662,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z579,Z4758,Z579,Z579⟩,⟨(R u96 Z1588 96),(R Z5452 u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2433 107),Z6976,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3839,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R (R Z4935 u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z5728,Z1903,Z1903⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7203,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4164,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,Z5138,Z1025,Z1025⟩,⟨Z2071,Z6725,Z2071,Z2071⟩,⟨Z2914,Z7476,Z2914,Z2914⟩⟩,⟨⟨Z462,Z4540,Z462,Z462⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5261 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2257,Z6871,Z2257,Z2257⟩,⟨Z3353,Z7720,Z3353,Z3353⟩⟩,⟨⟨Z611,(R Z4780 u86 86),Z611,Z611⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z7038,Z2472,Z2472⟩,Z3586⟩⟩,⟨⟨⟨Z87,(R Z3927 u100 100),Z87,Z87⟩,⟨(R Z913 u86 86),(R Z5036 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1957,Z5771,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7274,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4224 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u54 Z1083 54),Z5172,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2115 121),Z6756,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z7517,Z3018,Z3018⟩⟩,⟨⟨Z522,Z4668,Z522,Z522⟩,⟨(R Z1388 u92 92),(R Z5289 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2284,Z6898,Z2284,Z2284⟩,Z3422⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4842 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1735,(R Z5536 u93 93),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z7063,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,⟨Z950,(R Z5066 u86 86),Z950,Z950⟩,⟨(R u7 Z1996 7),Z5833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2839,Z7326,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),Z4346,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5191,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6795,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3071,Z7599,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z554 28),Z4726,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1459,(R Z5308 u86 86),Z1459,Z1459⟩,⟨(R Z2347 u125 125),Z6928,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R u71 Z742 71),Z4878,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R Z5660 u100 100),Z1768,Z1768⟩,⟨(R (R Z2611 u118 118) u122 122),Z7086,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4886,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u43 43),(R Z5669 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2642 116),Z7091,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z181,Z4036,Z181,Z181⟩,⟨Z966,(R Z5071 u86 86),Z966,Z966⟩,⟨(R u71 Z2013 71),Z5841,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z7364,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z364 71),Z4362,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5212 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2216 107),Z6802,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3231,Z7612,Z3231,Z3231⟩⟩,⟨⟨(R u28 Z560 28),(R Z4736 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5419 u93 93) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,Z6938,Z2415,Z2415⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4909 u78 78) u100 100),Z811,Z811⟩,⟨(R Z1844 u52 52),(R Z5701 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2693 116),Z7149,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z247,(R Z4116 u78 78),Z247,Z247⟩,⟨Z999,(R Z5111 u93 93),Z999,Z999⟩,⟨Z2042,Z5863,Z2042,Z2042⟩,⟨Z2872,Z7428,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z424 65),(R Z4487 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1225 96),(R (R Z5248 u86 86) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2236 107),Z6836,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3318,Z7675,Z3318,Z3318⟩⟩,⟨⟨Z590,Z4766,Z590,Z590⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5462,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2439 107),Z7001,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z873 26),(R (R Z4977 u78 78) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1919,Z5740,Z1919,Z1919⟩,⟨Z2735,Z7221,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z4178,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,Z5149,Z1047,Z1047⟩,⟨(R Z2079 u100 100),Z6735,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2945 57),Z7495,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4582,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1347 28),(R Z5266 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2262,Z6886,Z2262,Z2262⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4803,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1701 65),Z5500,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7048,Z2487,Z2487⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3982 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z5051 u78 78),Z924,Z924⟩,⟨(R (R Z1975 u110 110) u118 118),Z5778,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7295,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4247 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),Z5177,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6764,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z7540,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z531,Z4684,Z531,Z531⟩,⟨Z1393,(R Z5295 u86 86),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6906,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5575 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7071,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),Z4891,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u107 Z1808 107),(R Z5683 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2646 116),Z7102,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z190 u100 100),Z4046,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z970,Z5091,Z970,Z970⟩,⟨(R u71 Z2021 71),Z5848,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2855,Z7378,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),(R Z4380 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5217 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2221 107),Z6810,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7622,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R Z4748 u78 78),Z564,Z564⟩,⟨(R Z1576 u32 32),(R Z5429 u93 93),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2426 u43 43),Z6942,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4920 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z5705 u100 100),Z1894,Z1894⟩,⟨(R u116 Z2699 116),Z7163,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z270,(R Z4136 u93 93),Z270,Z270⟩,⟨(R u116 Z1006 116),(R Z5128 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2053,Z5872,Z2053,Z2053⟩,⟨Z2876,Z7456,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),(R Z4500 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1231 u86 86),(R (R Z5253 u86 86) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2240 107),Z6859,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7705,Z3325,Z3325⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4772 u86 86) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5471,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u107 Z2444 107),Z7016,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z882 26),(R Z5006 u78 78),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1923,Z5747,Z1923,Z1923⟩,⟨Z2764,Z7242,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),Z4184,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1072 u86 86),Z5155,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4628,Z493,Z493⟩,⟨Z1378,(R Z5273 u86 86),Z1378,Z1378⟩,⟨(R u107 Z2271 107),Z6890,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3382,Z7787,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),Z4810,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R (R Z2503 u110 110) u128 128),Z7055,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3611⟩⟩,⟨⟨⟨Z141,(R Z4002 u100 100),Z141,Z141⟩,⟨Z940,(R Z5056 u78 78),Z940,Z940⟩,⟨(R u7 Z1984 7),Z5788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7301,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4322 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5182,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2138,Z6774,Z2138,Z2138⟩,⟨(R u121 Z3048 121),Z7553,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4698,Z546,Z546⟩,⟨(R u28 Z1402 28),(R Z5301 u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2334,Z6920,Z2334,Z2334⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z4857,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R Z5585 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z7076,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z790 96),Z4897,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1822,(R Z5690 u100 100),Z1822,Z1822⟩,⟨Z2651,Z7114,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4062 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z5096,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨Z2860,Z7385,Z2860,Z2860⟩⟩,⟨⟨Z387,(R Z4408 u93 93),Z387,Z387⟩,⟨Z1195,(R Z5221 u86 86),Z1195,Z1195⟩,⟨(R u107 Z2225 107),Z6815,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3256,Z7654,Z3256,Z3256⟩⟩,⟨⟨Z574,(R Z4754 u93 93),Z574,Z574⟩,⟨(R u96 Z1584 96),(R Z5447 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2430,Z6955,Z2430,Z2430⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u65 Z849 65),(R (R Z4931 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5713,Z1899,Z1899⟩,⟨(R u116 Z2707 116),Z7182,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4150,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u116 Z1015 116),(R Z5134 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2059,Z6717,Z2059,Z2059⟩,⟨(R (R Z2903 u52 52) u64 64),Z7468,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z453,Z4529,Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5257 u86 86) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,⟨Z3337,Z7713,Z3337,Z3337⟩⟩,⟨⟨Z602,(R Z4777 u86 86),Z602,Z602⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z7026,Z2459,Z2459⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,(R Z5019 u78 78),Z906,Z906⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),Z7265,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4194 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,Z5168,Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z6745,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z7514,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4652,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1385,(R Z5286 u86 86),Z1385,Z1385⟩,⟨(R u107 Z2278 107),Z6895,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4824 u93 93),Z663,Z663⟩,⟨Z1724,(R (R Z5521 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2507,Z7060,Z2507,Z2507⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,⟨Z945,(R Z5062 u86 86),Z945,Z945⟩,⟨(R u7 Z1992 7),Z5825,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,Z7308,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z340 7),Z4340,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5188,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6787,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7572,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z551,Z4716,Z551,Z551⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5305 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6925,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3454⟩,⟨⟨(R u71 Z736 71),Z4865,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1764 u100 100),(R Z5657 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2589 116),Z7082,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,Z4902,Z802,Z802⟩,⟨Z1829,(R Z5695 u100 100),Z1829,Z1829⟩,⟨Z2657,Z7145,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4092 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,Z5100,Z982,Z982⟩,⟨Z2035,Z5859,Z2035,Z2035⟩,⟨Z2865,Z7400,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R Z4474 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R (R Z5232 u86 86) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2232 107),Z6832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7666,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z581,Z4761,Z581,Z581⟩,⟨(R u96 Z1589 96),Z5454,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2434 107),Z6978,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z4954 u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z5732,Z1905,Z1905⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7204,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4168,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5142,Z1032,Z1032⟩,⟨Z2072,Z6731,Z2072,Z2072⟩,⟨(R u116 Z2923 116),Z7478,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z470,Z4548,Z470,Z470⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5262 u86 86),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2258,Z6873,Z2258,Z2258⟩,⟨Z3355,Z7722,Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4781 u86 86),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5495,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7040,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u90 90),(R Z5040 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1963,Z5772,Z1963,Z1963⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7284,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4232 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1086 54),Z5173,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2117 121),Z6757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z7518,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4670,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1389 u92 92),(R Z5290 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2287,Z6900,Z2287,Z2287⟩,Z3424⟩,⟨⟨Z705,(R Z4843 u100 100),Z705,Z705⟩,⟨Z1743,(R Z5539 u93 93),Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z7064,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩⟩,⟨⟨⟨Z165,Z4026,Z165,Z165⟩,⟨Z952,(R Z5067 u86 86),Z952,Z952⟩,⟨(R u7 Z1997 7),Z5835,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2842,Z7334,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4348,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5192,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6798,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7600,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4730,Z555,Z555⟩,⟨Z1461,(R Z5309 u86 86),Z1461,Z1461⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,Z3470⟩,⟨⟨(R u71 Z745 71),Z4880,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5661 u100 100),Z1771,Z1771⟩,⟨Z2613,Z7087,Z2613,Z2613⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
