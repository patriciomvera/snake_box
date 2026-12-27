import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s20166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053967664244621340) (lf 90117) (lf 90117)) (node (lf 11216124826914795094032) (lf 8855491114249139077204) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 140202833862871) (lf 3318163)) (node (node (lf 3288473609) (lf 9150666016837537234984) (lf 3288473609) (lf 3288473609)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 1116976278524887064)) (node (node (lf 10404224881745549475850) (lf 1144030862041055284) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 114912724082885) (lf 2023635) (lf 9371864807339775852568)) (node (node (lf 127004935774371) (lf 8855464076158700388406) (lf 127004935774371) (lf 127004935774371)) (lf 9076798002144061571222) (lf 3277079) (lf 117653515960348))) (node (node (node (lf 106663500726404) (lf 954855485616848936) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802505322647) (lf 8486511200076538052698) (lf 135802505322647) (lf 135802505322647)) (lf 53332287299617) (lf 3457387)) (node (node (lf 46732801155093) (lf 1080963973643681836) (lf 46732801155093) (lf 46732801155093)) (node (lf 13758931077) (lf 792710507210866700) (lf 13758931077) (lf 13758931077)) (lf 1925227) (lf 9371702677753190219800)) (node (node (lf 1826971) (lf 1053965465221333044) (lf 1826971) (lf 1826971)) (lf 62128917192721) (lf 17114800375) (lf 8265123213309972791320)) (node (node (lf 57727649128485) (lf 1117018059967332410) (lf 57727649128485) (lf 57727649128485)) (lf 12691900407449987498008) (lf 3195179) (lf 1053942375476805660))) (node (node (node (lf 7231862348606289805445) (lf 8486322021404397453352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8120606745) (lf 8855491120846208843872) (lf 8120606745) (lf 8120606745)) (lf 15504007363) (lf 3449251)) (node (node (lf 118207768879251) (lf 963870381587218484) (lf 118207768879251) (lf 118207768879251)) (node (lf 15503777987) (lf 972858890352525332) (lf 15503777987) (lf 15503777987)) (lf 69826572574823) (lf 1008889885857579032)) (node (node (lf 11476967587) (lf 1117024657037197364) (lf 11476967587) (lf 11476967587)) (lf 14698602707) (lf 2040054) (lf 8855473066865280729112)) (node (node (lf 96768365985928) (lf 8855446073854818779212) (lf 96768365985928) (lf 96768365985928)) (lf 15101272217) (lf 3473717) (lf 1035940071326973980))) (node (node (node (lf 221195) (lf 8412679160297501147176) (lf 221195) (lf 221195)) (node (lf 2089151) (lf 9372063014101892137072) (lf 2089151) (lf 2089151)) (lf 1892455) (lf 136347495333895)) (node (node (lf 48930482233353) (lf 963882476215304244) (lf 48930482233353) (lf 48930482233353)) (node (lf 118760544960648) (lf 7969786163542802956324) (lf 118760544960648) (lf 118760544960648)) (lf 62129856913457) (lf 8855256894083166552088)) (node (node (lf 125905424130181) (lf 8043735279319965663286) (lf 125905424130181) (lf 125905424130181)) (lf 118761551593620) (lf 3252619) (lf 1035920280117379100)) (node (node (lf 1351106279510409228) (lf 8486484175180238897236) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 794701) (lf 3162439) (lf 1026938369496236060)))) (node (node (node (node (lf 155659) (lf 1080990361923141660) (lf 155659) (lf 155659)) (node (lf 3959873587) (lf 9372026969911710318676) (lf 3959873587) (lf 3959873587)) (lf 14967070935) (lf 3424613)) (node (node (lf 5436219409) (lf 116553870114860) (lf 5436219409) (lf 5436219409)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 66527500755045) (lf 6715371531134182948888)) (node (node (lf 18143888236557) (lf 1080981565829988404) (lf 18143888236557) (lf 18143888236557)) (lf 112713499443340) (lf 1728691) (lf 8412670144302153367576)) (node (node (lf 126455112851618) (lf 9371981917422762115126) (lf 126455112851618) (lf 126455112851618)) (lf 1777753) (lf 3293467) (lf 126450682724380))) (node (node (node (lf 4630585349) (lf 1026913080728518696) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220161174) (lf 8486529214475047567450) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123709957996704) (lf 3408241)) (node (node (lf 83572884127876) (lf 963886874261880876) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377247941) (lf 7969687075554907602964) (lf 125908377247941) (lf 125908377247941)) (lf 1630361895557480490) (lf 954846689523761176)) (node (node (lf 999903581619568790) (lf 1035953265466703924) (lf 999903581619568790) (lf 999903581619568790)) (lf 15101206733) (lf 17114783975) (lf 9150566928849641881624)) (node (node (lf 3288670217) (lf 8486457149184428113996) (lf 3288670217) (lf 3288670217)) (lf 15101272279) (lf 3440941) (lf 116553870163996))) (node (node (node (lf 581639) (lf 963862685005856808) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 9372026976508780085344) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3416479)) (node (node (lf 12282159251) (lf 1035927976698888244) (lf 12282159251) (lf 12282159251)) (node (lf 14564253893) (lf 972859989864153110) (lf 14564253893) (lf 14564253893)) (lf 110621361578709332299202606) (lf 1080947480969248792)) (node (node (lf 12013854883) (lf 1008906378532044854) (lf 12013854883) (lf 12013854883)) (lf 1744981) (lf 2089087) (lf 9150638986443679940632)) (node (node (lf 90068884478223274941366282) (lf 8855464088253328293964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376087635) (lf 3309881) (lf 1144026463994478620))) (node (node (node (lf 42334217805837) (lf 8412697174696010661928) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243169) (lf 675614717875765256) (lf 12819243169) (lf 12819243169)) (lf 61029808136231) (lf 83566373601304)) (node (node (lf 84122774184073) (lf 1035940071326974004) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291179273090748661770) (lf 972867686445547556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657386792662138928) (lf 981868287690752024)) (node (node (lf 125355399856260) (lf 8634031089679745056822) (lf 125355399856260) (lf 125355399856260)) (lf 52232775720983) (lf 3211529) (lf 100059182366748)) (node (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (lf 630813) (lf 3293511) (lf 1026940568519524380)))) (node (node (node (node (lf 548883) (lf 92362466754600) (lf 548883) (lf 548883)) (node (lf 1387137825643986964) (lf 8486511197877514797142) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1843297) (lf 3424615)) (node (node (lf 10134659219) (lf 131948911951916) (lf 10134659219) (lf 10134659219)) (node (lf 11953940565911115702276) (lf 8781316788803793485836) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 66527500754985) (lf 7895963151853741735960)) (node (node (lf 18143888187405) (lf 1026940568519524404) (lf 18143888187405) (lf 18143888187405)) (lf 7449747535) (lf 8121147495) (lf 9150539907251877609496)) (node (node (lf 2751782949) (lf 9372062982216054931510) (lf 2751782949) (lf 2751782949)) (lf 66526963769431) (lf 3195173) (lf 139646432870428))) (node (node (node (lf 11074084997) (lf 1116985074618105896) (lf 11074084997) (lf 11074084997)) (node (lf 3691421737) (lf 8486529217773582450784) (lf 3691421737) (lf 3691421737)) (lf 6913040483) (lf 3359091)) (node (node (lf 116558434312324) (lf 1008923970718318636) (lf 116558434312324) (lf 116558434312324)) (node (lf 8412670172895966150788) (lf 7969732111551181389844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129207851638955) (lf 1116976278525018136)) (node (node (lf 1319065) (lf 1144039658134208564) (lf 1319065) (lf 1319065)) (lf 131956429430988) (lf 16577781943) (lf 8855446045267516456984)) (node (node (lf 97318121824421) (lf 9371900864724097204300) (lf 97318121824421) (lf 97318121824421)) (lf 14564384921) (lf 3211569) (lf 125351036928028))) (node (node (node (lf 9740061028098481635332) (lf 8265060171711282511912) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564735) (lf 9150639028225121796196) (lf 1564735) (lf 1564735)) (lf 1603336999258325028) (lf 3441023)) (node (node (lf 1253401) (lf 1144014369366392884) (lf 1253401) (lf 1253401)) (node (lf 14564253833) (lf 7969759136447480545306) (lf 14564253833) (lf 14564253833)) (lf 140203773485287) (lf 7527091320773662916632)) (node (node (lf 8338730055520019054755) (lf 8265060179407863906358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5704818709) (lf 1720444884563509310) (lf 92361929850908)) (node (node (lf 1917099) (lf 9150621000632472748108) (lf 1917099) (lf 1917099)) (lf 122060489244826) (lf 3522875) (lf 1026937269984591900))) (node (node (node (lf 13691363460) (lf 8855446054063609479208) (lf 13691363460) (lf 13691363460)) (node (lf 4765294659) (lf 972852293282758664) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 954846689523630104)) (node (node (lf 720660063086346376) (lf 963886874261880884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 119860459299010) (lf 792726999885283370) (lf 119860459299010) (lf 119860459299010)) (lf 16175186128) (lf 7896125281440327368728)) (node (node (lf 56628540153895) (lf 8265123229802647207990) (lf 56628540153895) (lf 56628540153895)) (lf 103367511432038939215151126) (lf 3326217) (lf 123151745122332)) (node (node (lf 4228243495) (lf 9150593983432754987092) (lf 4228243495) (lf 4228243495)) (lf 69825498701911) (lf 3211601) (lf 1144034160575987740)))) (node (node (node (node (lf 1597573) (lf 1116985074618040360) (lf 1597573) (lf 1597573)) (node (lf 3691307031) (lf 9371954913417183887446) (lf 3691307031) (lf 3691307031)) (lf 53332690018337) (lf 3309929)) (node (node (lf 14161207443) (lf 954863182198259756) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 738667311682322444) (lf 125907840311491) (lf 125907840311491)) (lf 66528037642281) (lf 8486258962213521129496)) (node (node (lf 1564833) (lf 1117012562409111604) (lf 1564833) (lf 1564833)) (lf 7449731143) (lf 8523800663) (lf 8412679151501408124952)) (node (node (lf 7046766631) (lf 1117009263874179130) (lf 7046766631) (lf 7046766631)) (lf 53332287332377) (lf 3260711) (lf 981884780365135900))) (node (node (node (lf 13221601413) (lf 7896026211044618059816) (lf 13221601413) (lf 13221601413)) (node (lf 8120623145) (lf 8634112177562782056544) (lf 8120623145) (lf 8120623145)) (lf 15772459235) (lf 3252619)) (node (node (lf 10256777044238889312262) (lf 1117018059967332396) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12027736546106338197510) (lf 7674755343157132083220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207784521898) (lf 918817891967991832)) (node (node (lf 2617548835) (lf 1144040757645852724) (lf 2617548835) (lf 2617548835)) (lf 14430150867) (lf 8121147497) (lf 8855464059666025971736)) (node (node (lf 792726454291169416) (lf 8855419052257054507084) (lf 792726454291169416) (lf 792726454291169416)) (lf 16711885013) (lf 3326257) (lf 963882476215304220))) (node (node (node (lf 11342520453) (lf 8265096200508301541416) (lf 11342520453) (lf 11342520453)) (node (lf 1432213954964668462) (lf 9150666050922397696102) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 15369781412) (lf 123151744991239)) (node (node (lf 1677910025) (lf 131948912001076) (lf 1677910025) (lf 1677910025)) (node (lf 14564335753) (lf 8191237162221244547104) (lf 14564335753) (lf 14564335753)) (lf 139654084813030) (lf 8264961083723387158552)) (node (node (lf 55528894308389) (lf 8855355989767643299894) (lf 55528894308389) (lf 55528894308389)) (lf 118761551708356) (lf 140204243140798) (lf 954855485616750620)) (node (node (lf 24741897609229) (lf 8855401042256591503444) (lf 24741897609229) (lf 24741897609229)) (lf 745557) (lf 3350935) (lf 1117009263874179100))) (node (node (node (lf 647215) (lf 9150611973642008690728) (lf 647215) (lf 647215)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 1026904284635299864)) (node (node (lf 972865490711134344) (lf 1035944469373550644) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1679437) (lf 8191291225207982391364) (lf 1679437) (lf 1679437)) (lf 974947) (lf 8486421091800106762264)) (node (node (lf 88859811120682653817520134) (lf 8855446061760190873654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 122609976631495) (lf 3260687) (lf 100059182432284)) (node (node (lf 62125695672361) (lf 8634112170965712289876) (lf 62125695672361) (lf 62125695672361)) (lf 12913288357932668993614) (lf 3424599) (lf 1080987063388209180))))) (node (node (node (node (node (lf 155653) (lf 1080989262411497500) (lf 155653) (lf 155653)) (node (lf 16174686377) (lf 9150639019429028773972) (lf 16174686377) (lf 16174686377)) (lf 15101321431) (lf 3514795)) (node (node (lf 5435957257) (lf 9372062974519473537064) (lf 5435957257) (lf 5435957257)) (node (lf 15235342531) (lf 7231790286609372577804) (lf 15235342531) (lf 15235342531)) (lf 1108012517094375590) (lf 1143997876691763224)) (node (node (lf 14698111123) (lf 981902372551442484) (lf 14698111123) (lf 14698111123)) (lf 114362968260804) (lf 2023603) (lf 7896161310237346398232)) (node (node (lf 127005875314855) (lf 9150611981338590085174) (lf 127005875314855) (lf 127005875314855)) (lf 9076770979996205891734) (lf 3293463) (lf 119852807651356))) (node (node (node (lf 1089541) (lf 963862685005807656) (lf 1089541) (lf 1089541)) (node (lf 135801968320663) (lf 8855446081551400173658) (lf 135801968320663) (lf 135801968320663)) (lf 123710025179297) (lf 3162479)) (node (node (lf 46732801187861) (lf 1116992771199516716) (lf 46732801187861) (lf 46732801187861)) (node (lf 15369674949) (lf 7969930265536739541004) (lf 15369674949) (lf 15369674949)) (lf 1630363545429098570) (lf 83566373732376)) (node (node (lf 1564823) (lf 1080987063388209204) (lf 1564823) (lf 1564823)) (lf 12396644407632502292496) (lf 16712130791) (lf 8412697165899917639704)) (node (node (lf 2751766537) (lf 8043735291414593568844) (lf 2751766537) (lf 2751766537)) (lf 123709622509781) (lf 3244331) (lf 1080963973643681820))) (node (node (node (lf 73735) (lf 8855256902879259574312) (lf 73735) (lf 73735)) (node (lf 8120508441) (lf 9150639026026098540640) (lf 8120508441) (lf 8120508441)) (lf 15504007331) (lf 3473785)) (node (node (lf 12282175639) (lf 981884780365135924) (lf 12282175639) (lf 12282175639)) (node (lf 15503909063) (lf 8781623037976501747732) (lf 15503909063) (lf 15503909063)) (lf 69826572574799) (lf 1026904284635496472)) (node (node (lf 12013838499) (lf 1144046255204073524) (lf 12013838499) (lf 12013838499)) (lf 14430134419) (lf 16712122584) (lf 9150620972045170425880)) (node (node (lf 1400875) (lf 9150593979034708475980) (lf 1400875) (lf 1400875)) (lf 16711884953) (lf 3522869) (lf 1053954470104891420))) (node (node (node (lf 352267) (lf 9150548923247225389096) (lf 352267) (lf 352267)) (node (lf 17114325175) (lf 5460866824533992112136) (lf 17114325175) (lf 17114325175)) (lf 61029942616135) (lf 136347495333899)) (node (node (lf 5972959257) (lf 981896874993221684) (lf 5972959257) (lf 5972959257)) (node (lf 118761216065672) (lf 792723701350400036) (lf 118761216065672) (lf 118761216065672)) (lf 62129856716849) (lf 9150404799263056248856)) (node (node (lf 92370051022980) (lf 8265096208204882935862) (lf 92370051022980) (lf 92370051022980)) (lf 1761367) (lf 3318163) (lf 1080956277062172700)) (node (node (lf 3288719403) (lf 8855419056655101018196) (lf 3288719403) (lf 3288719403)) (lf 794653) (lf 3211591) (lf 1117010363385823260)))) (node (node (node (node (lf 286731) (lf 1117019159478976540) (lf 286731) (lf 286731)) (node (lf 12282388643) (lf 9372062998708729348180) (lf 12282388643) (lf 12282388643)) (lf 17114587355) (lf 3457381)) (node (node (lf 1543675923) (lf 119852807651372) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 7969660049559096819724) (lf 55531042086981) (lf 55531042086981)) (lf 57731273498665) (lf 756688304174596120)) (node (node (lf 2214830107) (lf 1117010363385823284) (lf 2214830107) (lf 2214830107)) (lf 114362968211596) (lf 135255098540210) (lf 8486457120597125791768)) (node (node (lf 126456052383911) (lf 9150639002936354357302) (lf 126456052383911) (lf 126456052383911)) (lf 53332287348821) (lf 3244321) (lf 128649974415388))) (node (node (node (lf 4630814725) (lf 1035920280117477416) (lf 4630814725) (lf 4630814725)) (node (lf 1107986125593821334) (lf 8855464095949909688410) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1013431976446263456) (lf 3441009)) (node (node (lf 116558434312338) (lf 981901273039798316) (lf 116558434312338) (lf 116558434312338)) (node (lf 117111747289221) (lf 7674566191972782178324) (lf 117111747289221) (lf 117111747289221)) (lf 131407411962059) (lf 963853888912719896)) (node (node (lf 1318945) (lf 1053967664244621364) (lf 1318945) (lf 1318945)) (lf 16174948557) (lf 17114783959) (lf 9371927857734559154200)) (node (node (lf 7046832169) (lf 8634031101774372962380) (lf 7046832169) (lf 7046832169)) (lf 136904298930391) (lf 3457325) (lf 117653516009500))) (node (node (node (lf 79790579942186610048679940) (lf 1116985074618155048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1414164371814629418) (lf 9372063005305799114848) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731139018789) (lf 3359103)) (node (node (lf 118209782145171) (lf 1053942375476805684) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277897) (lf 7969714100451206758426) (lf 13356277897) (lf 13356277897)) (lf 132507192090855) (lf 1116976278525083672)) (node (node (lf 15235080355) (lf 1116992771199549494) (lf 15235080355) (lf 15235080355)) (lf 5704933445) (lf 69826438225983) (lf 9150666008041444212760)) (node (node (lf 90068884532267569981440010) (lf 9150611993433217990732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232909840411) (lf 3359035) (lf 963886874261880860))) (node (node (node (lf 80999653353768227677749252) (lf 9150566937645734903848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450145) (lf 7969687068957837836296) (lf 1450145) (lf 1450145)) (lf 108203214782563847118798918) (lf 819738698689249304)) (node (node (lf 88520954929289) (lf 1080976068271767604) (lf 88520954929289) (lf 88520954929289)) (node (lf 99740291233317385788735498) (lf 8781623046772594769956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657386792661942320) (lf 1008889885857628184)) (node (node (lf 125355601207428) (lf 9150539923744552026166) (lf 125355601207428) (lf 125355601207428)) (lf 48934106488855) (lf 3227913) (lf 112155286667292)) (node (node (lf 3154468903) (lf 8486511196778003169364) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3342663) (lf 1035947767908483100)))) (node (node (node (node (lf 548899) (lf 819747494782402600) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 8634085150467459645526) (lf 1499191) (lf 1499191)) (lf 6510338137) (lf 3457383)) (node (node (lf 10403094675) (lf 136347495333932) (lf 10403094675) (lf 10403094675)) (node (lf 14295802051) (lf 7969687071156861091852) (lf 14295802051) (lf 14295802051)) (lf 66528037642341) (lf 8043537104443686584344)) (node (node (lf 1946329101) (lf 1035947767908483124) (lf 1946329101) (lf 1946329101)) (lf 5302214727) (lf 8121147479) (lf 9371900836136794882072)) (node (node (lf 3288670247) (lf 1008918473160097850) (lf 3288670247) (lf 3288670247)) (lf 53332287348761) (lf 3162407) (lf 918834384642424860))) (node (node (node (lf 13221568645) (lf 1144006672784982056) (lf 13221568645) (lf 13221568645)) (node (lf 3691421721) (lf 8855464099248444571744) (lf 3691421721) (lf 3691421721)) (lf 7181475939) (lf 3391859)) (node (node (lf 1237015) (lf 1008926169741606956) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 738671709728833556) (lf 1630279) (lf 1630279)) (lf 130857656139978) (lf 1143997876691894296)) (node (node (lf 1843361) (lf 1053968763756265524) (lf 1843361) (lf 1843361)) (lf 1728595) (lf 16577650871) (lf 9150593950447406153752)) (node (node (lf 92919941079177) (lf 8265105227498765598796) (lf 92919941079177) (lf 92919941079177)) (lf 15101272277) (lf 3244337) (lf 128649974464540))) (node (node (node (lf 9740061028098951421958) (lf 8486421100596199784488) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 69823216705591) (lf 9150666049822886068324) (lf 69823216705591) (lf 69823216705591)) (lf 1603338648727093284) (lf 3473791)) (node (node (lf 18143619768329) (lf 116553870164020) (lf 18143619768329) (lf 18143619768329)) (node (lf 14564335813) (lf 7969786158045244817434) (lf 14564335813) (lf 14564335813)) (lf 1144046262788374758) (lf 7822239225953552613400)) (node (node (lf 1351717) (lf 8412634131997808754742) (lf 1351717) (lf 1351717)) (lf 119311307530437) (lf 140203773386943) (lf 92362466721820)) (node (node (lf 15704875170) (lf 9150666036628746534988) (lf 15704875170) (lf 15704875170)) (lf 122060489179290) (lf 3162431) (lf 1035944469373550620))) (node (node (node (lf 385041) (lf 9150593959243499175976) (lf 385041) (lf 385041)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 127008828350631) (lf 963853888912588824)) (node (node (lf 7969714099905612644488) (lf 981901273039798324) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128656552321218) (lf 7969876238833885413418) (lf 128656552321218) (lf 128656552321218)) (lf 16175186096) (lf 8043699234030272217112)) (node (node (lf 56628540203047) (lf 8412697182392592056374) (lf 56628540203047) (lf 56628540203047)) (lf 103367511432038939215052822) (lf 3244301) (lf 125351036813340)) (node (node (lf 7449468967) (lf 9371954912317672259668) (lf 7449468967) (lf 7449468967)) (lf 69825498701903) (lf 3244369) (lf 1026943867054456860)))) (node (node (node (node (lf 1335443) (lf 819747494782468136) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 9371981935014948159574) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3342697)) (node (node (lf 1220629) (lf 1008906378532012076) (lf 1220629) (lf 1220629)) (node (lf 125908377182403) (lf 7969759128750899150860) (lf 125908377182403) (lf 125908377182403)) (lf 13282160193960349040680) (lf 8633832914803465977880)) (node (node (lf 1826977) (lf 1144034160575987764) (lf 1826977) (lf 1826977)) (lf 7449862223) (lf 8523800631) (lf 8855401009271242670104)) (node (node (lf 57727112241161) (lf 981902372551442490) (lf 57727112241161) (lf 57727112241161)) (lf 66526426865689) (lf 3309863) (lf 1008906378532012060))) (node (node (node (lf 11074183301) (lf 8043600163634562908200) (lf 11074183301) (lf 11074183301)) (node (lf 8120623129) (lf 8855473106447699329120) (lf 8120623129) (lf 8120623129)) (lf 15369789635) (lf 3375481)) (node (node (lf 10256777044238822162438) (lf 100059450884148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736550504384708614) (lf 7969930269934786052116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999) (lf 954846689523826712)) (node (node (lf 2885984291) (lf 1080992560946430004) (lf 2885984291) (lf 2885984291)) (lf 14698586323) (lf 8121032793) (lf 9150611964845915668504)) (node (node (lf 96768366002340) (lf 9150566957436944203852) (lf 96768366002340) (lf 96768366002340)) (lf 14564368537) (lf 3375413) (lf 981896874993221660))) (node (node (node (lf 11342651529) (lf 8486457129393218813992) (lf 11342651529) (lf 11342651529)) (node (lf 11732696719070832541742) (lf 9372063008604333998182) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 125909249589412) (lf 123151744991243)) (node (node (lf 48929945346057) (lf 136347495383092) (lf 48929945346057) (lf 48929945346057)) (node (lf 118761216065732) (lf 747687705076613156) (lf 118761216065732) (lf 118761216065732)) (lf 139654017663206) (lf 8412535036313332006936)) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (lf 118761551708308) (lf 140203706269886) (lf 981877083783626780)) (node (node (lf 26941055082509) (lf 9150548947436481200212) (lf 26941055082509) (lf 26941055082509)) (lf 745549) (lf 3547567) (lf 1144030862041055260))) (node (node (node (lf 9961593105863934033926) (lf 8855473075661373751336) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 14161584323) (lf 6124985642184786214924) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 1035911484024258584)) (node (node (lf 972865490711117960) (lf 1053958868151468084) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 44535388921925) (lf 8191327254005001420868) (lf 44535388921925) (lf 44535388921925)) (lf 811059) (lf 8633995044390051610648)) (node (node (lf 88859811120685952419553286) (lf 9150593966940080570422) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 135804653068487) (lf 3293455) (lf 3892740124)) (node (node (lf 62125695672337) (lf 8855473099850629562452) (lf 62125695672337) (lf 62125695672337)) (lf 123710025195735) (lf 3490135) (lf 1117015860944044060))))) (node (node (node (node (node (lf 286725) (lf 1117018059967332380) (lf 286725) (lf 286725)) (node (lf 16107577512) (lf 9371999948313946046548) (lf 16107577512) (lf 16107577512)) (lf 17114603743) (lf 3375461)) (node (node (lf 3288604689) (lf 100059182432300) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 7305577262904345001996) (lf 14161633475) (lf 14161633475)) (lf 1108016365720617126) (lf 756688303235072024)) (node (node (lf 14631002258) (lf 1008923970718318644) (lf 14631002258) (lf 14631002258)) (lf 936861435992506508) (lf 1859795) (lf 8043735262827291246616)) (node (node (lf 127005875298467) (lf 8855473083357955145782) (lf 127005875298467) (lf 127005875298467)) (lf 9076798002144061472918) (lf 3326231) (lf 123151745187868))) (node (node (node (lf 872488965) (lf 981877083783725096) (lf 872488965) (lf 872488965)) (node (lf 855784546461073558) (lf 9150593986731289870426) (lf 855784546461073558) (lf 855784546461073558)) (lf 123709958062288) (lf 3285391)) (node (node (lf 117108257235091) (lf 954875276826345516) (lf 117108257235091) (lf 117108257235091)) (node (lf 14295801989) (lf 8191327223218675843084) (lf 14295801989) (lf 14295801989)) (lf 1630363545429098538) (lf 819738698689380376)) (node (node (lf 1826967) (lf 1117015860944044084) (lf 1826967) (lf 1826967)) (lf 12396716465226540220432) (lf 16712130775) (lf 8486484142194890063896)) (node (node (lf 7046766629) (lf 8265096220299510841420) (lf 7046766629) (lf 7046766629)) (lf 14564384981) (lf 3260715) (lf 1116992771199516700))) (node (node (node (lf 188423) (lf 9150404808059149271080) (lf 188423) (lf 188423)) (node (lf 1405189058061565992) (lf 9371999954911015813216) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 15772442819) (lf 3187075)) (node (node (lf 14429659287) (lf 1008906378532012084) (lf 14429659287) (lf 14429659287)) (node (lf 126458200121538) (lf 1071938082557460500) (lf 126458200121538) (lf 126458200121538)) (lf 69826438324327) (lf 1035911484024455192)) (node (node (lf 15235063971) (lf 1144050653250650164) (lf 15235063971) (lf 15235063971)) (lf 14698569923) (lf 16712122584) (lf 9371981900930087698456)) (node (node (lf 58827026571307) (lf 9371954907919625748556) (lf 58827026571307) (lf 58827026571307)) (lf 9150593986187843240088) (lf 3178809) (lf 1080976068271767580))) (node (node (node (lf 614411) (lf 9371909852132142661672) (lf 614411) (lf 614411)) (node (lf 1564849) (lf 7969624018563054534664) (lf 1564849) (lf 1564849)) (lf 61029942616103) (lf 756688302966538264)) (node (node (lf 5972893705) (lf 1008918473160097844) (lf 5972893705) (lf 5972893705)) (node (lf 118761216049288) (lf 7969849213937586257956) (lf 118761216049288) (lf 118761216049288)) (lf 62129454063665) (lf 9371765728147973521432)) (node (node (lf 125355601207458) (lf 8412670160794827784246) (lf 125355601207458) (lf 125355601207458)) (lf 48934106587207) (lf 3482023) (lf 1116985074618007580)) (node (node (lf 3288719399) (lf 9150566961834990714964) (lf 3288719399) (lf 3288719399)) (lf 696397) (lf 3227975) (lf 1144031961552699420)))) (node (node (node (node (lf 548875) (lf 1117021358502264860) (lf 548875) (lf 548875)) (node (lf 12282388627) (lf 9150566962934502342742) (lf 12282388627) (lf 12282388627)) (lf 17114587351) (lf 3539301)) (node (node (lf 1812111379) (lf 123151745187884) (lf 1812111379) (lf 1812111379)) (node (lf 11953940561512599404548) (lf 8191020978444014092300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66528037642343) (lf 7527028270378879615000)) (node (node (lf 15944730714125) (lf 1144031961552699444) (lf 15944730714125) (lf 15944730714125)) (lf 5436465223) (lf 2023543) (lf 8634031073187070640152)) (node (node (lf 126456052375714) (lf 9150666024534118629430) (lf 126456052375714) (lf 126456052375714)) (lf 66526426882133) (lf 3277089) (lf 131948911951900))) (node (node (node (lf 9463472261) (lf 1053934678895394856) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220062870) (lf 9150612001129799385178) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123709555343520) (lf 3457393)) (node (node (lf 954846693886673028) (lf 1008922871206674476) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840311429) (lf 7969714097152671875092) (lf 125907840311429) (lf 125907840311429)) (lf 131407411962027) (lf 981868287690637336)) (node (node (lf 10625756950164750401552) (lf 1080989262411497524) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 132506252353741) (lf 17114783927) (lf 8412724187497681911832)) (node (node (lf 57727649128457) (lf 8855392030659290234956) (lf 57727649128457) (lf 57727649128457)) (lf 123709622509721) (lf 3522861) (lf 119852807700508))) (node (node (node (lf 9739988966106397196292) (lf 7822338313941447966760) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1414164371814629402) (lf 8855473108646722584676) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1603338648727339076) (lf 3383707)) (node (node (lf 14429905047) (lf 1080963973643681844) (lf 14429905047) (lf 14429905047)) (node (lf 14564335815) (lf 7969732114849716273178) (lf 14564335815) (lf 14564335815)) (lf 140203907735787) (lf 1143997876691959832)) (node (node (lf 12013887651) (lf 7822338321638029361206) (lf 12013887651) (lf 12013887651)) (lf 5973385237) (lf 1720444884563640414) (lf 9372026936926361485336)) (node (node (lf 1400994) (lf 9371972922318135263308) (lf 1400994) (lf 1400994)) (lf 122610245066955) (lf 3391803) (lf 981901273039798300))) (node (node (node (lf 1155204) (lf 8412724196293774934056) (lf 1155204) (lf 1155204)) (node (lf 12752126112) (lf 7969849198544423469064) (lf 12752126112) (lf 12752126112)) (lf 108203214782563847118798886) (lf 83566776254488)) (node (node (lf 119307280507017) (lf 1117004865827602484) (lf 119307280507017) (lf 119307280507017)) (node (lf 129206375243971) (lf 1071946878650482724) (lf 129206375243971) (lf 129206375243971)) (lf 1657386792259289136) (lf 1116976278525132824)) (node (node (lf 1368103) (lf 8043744286519220420662) (lf 1368103) (lf 1368103)) (lf 52232641372183) (lf 3260681) (lf 116553870049308)) (node (node (lf 4228243499) (lf 8634085149367948017748) (lf 4228243499) (lf 4228243499)) (lf 53332690034775) (lf 3195211) (lf 1080983764853276700)))) (node (node (node (node (lf 1204357) (lf 1008898681950535720) (lf 1204357) (lf 1204357)) (node (lf 4228309031) (lf 8855446079352376918102) (lf 4228309031) (lf 4228309031)) (lf 6510338129) (lf 3178857)) (node (node (lf 12013707411) (lf 139646432870444) (lf 12013707411) (lf 12013707411)) (node (lf 15369543875) (lf 7969714092754625363980) (lf 15369543875) (lf 15369543875)) (lf 62129454227497) (lf 8264898033328603856920)) (node (node (lf 1319067) (lf 1053962166686400564) (lf 1319067) (lf 1319067)) (lf 6375989323) (lf 8121147447) (lf 8043744270026546003992)) (node (node (lf 57727649128487) (lf 1008922871206674490) (lf 57727649128487) (lf 57727649128487)) (lf 66526426882073) (lf 3211559) (lf 954863182198259740))) (node (node (node (lf 10000375941) (lf 7527091329569755938856) (lf 10000375941) (lf 10000375941)) (node (lf 8120623157) (lf 9150612004428334268512) (lf 8120623157) (lf 8120623157)) (lf 7181492323) (lf 3424627)) (node (node (lf 10256632912558071889926) (lf 1117015860944044076) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 56630687883331) (lf 7969759133148945661972) (lf 56630687883331) (lf 56630687883331)) (lf 130857656139946) (lf 819738698689445912)) (node (node (lf 15100813465) (lf 1080990361923141684) (lf 15100813465) (lf 15100813465)) (lf 6107603027) (lf 9372063017957162926262) (lf 9371954879332323426328)) (node (node (lf 97318121824393) (lf 8265123241897275113548) (lf 97318121824393) (lf 97318121824393)) (lf 136904298930389) (lf 3260721) (lf 136347495383068))) (node (node (node (lf 92919001325701) (lf 8855355982071061905448) (lf 92919001325701) (lf 92919001325701)) (node (lf 69823216705583) (lf 9372063007504822370404) (lf 69823216705583) (lf 69823216705583)) (lf 125909316706469) (lf 3506559)) (node (node (lf 2214797335) (lf 123151745237044) (lf 2214797335) (lf 2214797335)) (node (lf 14027366537) (lf 7674728328156437577760) (lf 14027366537) (lf 14027366537)) (lf 131957436268774) (lf 7896026202248525037592)) (node (node (lf 29140078370853) (lf 8486421108292781178934) (lf 29140078370853) (lf 29140078370853)) (lf 119311307530389) (lf 140204243271902) (lf 819747494782369820)) (node (node (lf 26941055131685) (lf 8265105231896812109908) (lf 26941055131685) (lf 26941055131685)) (lf 120410617757850) (lf 3244351) (lf 1053958868151468060))) (node (node (node (lf 647185) (lf 8486529186987256873000) (lf 647185) (lf 647185)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 981868287690506264)) (node (node (lf 972865490711134356) (lf 1008922871206674484) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 128657491853515) (lf 972870984980430890) (lf 128657491853515) (lf 128657491853515)) (lf 132507124760752) (lf 8265060162915189489688)) (node (node (lf 88858040197222780681601030) (lf 9150566945342316298294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 122610110881943) (lf 3162383) (lf 136347495268380)) (node (node (lf 7449600047) (lf 9150611997831264501844) (lf 7449600047) (lf 7449600047)) (lf 69825364451415) (lf 3342673) (lf 1035951066443415580)))) (node (node (node (node (lf 1597587) (lf 92362869473320) (lf 1597587) (lf 1597587)) (node (lf 105015642841239) (lf 9150666042126304673878) (lf 105015642841239) (lf 105015642841239)) (lf 6510288977) (lf 3391851)) (node (node (lf 29139004497941) (lf 1026920777309929516) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295867589) (lf 765688909446594572) (lf 14295867589) (lf 14295867589)) (lf 13282196222757368004648) (lf 8855193843688383250456)) (node (node (lf 1269911) (lf 1026943867054456884) (lf 1269911) (lf 1269911)) (lf 1712209) (lf 7986798679) (lf 9150548914451132366872)) (node (node (lf 3288670245) (lf 1008926169741606970) (lf 3288670245) (lf 3288670245)) (lf 66526963769369) (lf 3326247) (lf 1026920777309929500))) (node (node (node (lf 13221666949) (lf 8264961092519480180776) (lf 13221666949) (lf 13221666949)) (node (lf 3557105689) (lf 9150621011627589025888) (lf 3557105689) (lf 3557105689)) (lf 15369789603) (lf 3408249)) (node (node (lf 10268893331) (lf 918834384642424884) (lf 10268893331) (lf 10268893331)) (node (lf 12027736550504854511622) (lf 8191291198819703324692) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 62129856929895) (lf 963853888912785432)) (node (node (lf 2886000675) (lf 1117021358502264884) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 1693419988264484952) (lf 9371972893730832941080)) (node (node (lf 92919873962120) (lf 8412724216084984234060) (lf 92919873962120) (lf 92919873962120)) (lf 136903762026649) (lf 3391797) (lf 1008918473160097820))) (node (node (node (lf 92369178402948) (lf 8855392010868080934952) (lf 92369178402948) (lf 92369178402948)) (node (lf 1564855) (lf 9150666053121420951658) (lf 1564855) (lf 1564855)) (lf 125909249589412) (lf 100059182366727)) (node (node (lf 5972893719) (lf 139646432919604) (lf 5972893719) (lf 5972893719)) (node (lf 972891882010476680) (lf 7969759141945038684196) (lf 972891882010476680) (lf 972891882010476680)) (lf 1974385) (lf 8486322012608304431128)) (node (node (lf 88255274414891845003001860) (lf 9371864823832450269238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 972894631594852500) (lf 1148553160883421374) (lf 1008898681950502940)) (node (node (lf 1351106279510458404) (lf 9371909876321398472788) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 745501) (lf 3195205) (lf 981902372551442460))) (node (node (node (lf 1140957193) (lf 9150620980841263448104) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 6272559594774731063308) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846534) (lf 1053925882802176024)) (node (node (lf 1269787) (lf 1080980466318344244) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 8191327255104513048646) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770) (lf 8855355973274968883224)) (node (node (lf 88859811120685952352403462) (lf 9371954895824997842998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9076798002144061571270) (lf 3162391) (lf 112155286732828)) (node (node (lf 11215841098488869093392) (lf 9150621005030519259220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 140202833862875) (lf 3342681) (lf 1144037459110920220))))) (node (node (node (node (node (lf 548869) (lf 1144039658134208540) (lf 548869) (lf 548869)) (node (lf 3959857203) (lf 9150666041026793046100) (lf 3959857203) (lf 3959857203)) (lf 140202699612375) (lf 3391845)) (node (node (lf 5436088337) (lf 112155286732844) (lf 5436088337) (lf 5436088337)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 62129454243941) (lf 756688303771942936)) (node (node (lf 18143888236565) (lf 1026938369496236084) (lf 18143888236565) (lf 18143888236565)) (lf 114362968260748) (lf 1859763) (lf 8265096191712208519192)) (node (node (lf 100066833784994) (lf 9150620988537844842550) (lf 100066833784994) (lf 100066833784994)) (lf 9076798001593970114710) (lf 3277083) (lf 125351036878876))) (node (node (node (lf 2483101701) (lf 1008898681950601256) (lf 2483101701) (lf 2483101701)) (node (lf 1107989974220161190) (lf 9371954915616207143002) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123709958062240) (lf 3375473)) (node (node (lf 117108257235077) (lf 1008918473160097836) (lf 117108257235077) (lf 117108257235077)) (node (lf 15369543813) (lf 972854492306014220) (lf 15369543813) (lf 15369543813)) (lf 1630363545428901930) (lf 918817891967926296)) (node (node (lf 1827007) (lf 1144037459110920244) (lf 1827007) (lf 1827007)) (lf 12396716473473078771728) (lf 16712130743) (lf 8855419023669752184856)) (node (node (lf 57727112224777) (lf 8412670172889455689804) (lf 57727112224777) (lf 57727112224777)) (lf 119311441764505) (lf 3391789) (lf 112155286781980))) (node (node (node (lf 319495) (lf 9371765736944066543656) (lf 319495) (lf 319495)) (node (lf 1405189058061467672) (lf 9150666047623862812768) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 15772442787) (lf 3219847)) (node (node (lf 118209782161559) (lf 1026920777309929524) (lf 118209782161559) (lf 118209782161559)) (node (lf 14027382981) (lf 720658410730946582) (lf 14027382981) (lf 14027382981)) (lf 110620845065368920025317422) (lf 1053925882802372632)) (node (node (lf 11476983971) (lf 918834384642457654) (lf 11476983971) (lf 11476983971)) (lf 14698569875) (lf 2040024) (lf 8855491081263790243864)) (node (node (lf 58827831877675) (lf 8486529206778466173004) (lf 58827831877675) (lf 58827831877675)) (lf 1794139) (lf 3277113) (lf 1117004865827602460))) (node (node (node (lf 1155085) (lf 8265123222106065813544) (lf 1155085) (lf 1155085)) (node (lf 1564833) (lf 7969660047360073564168) (lf 1564833) (lf 1564833)) (lf 57731273252903) (lf 83565836730392)) (node (node (lf 88520954929301) (lf 1026932871938015284) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663051) (lf 8191327236412815376420) (lf 1663051) (lf 1663051)) (lf 1657386792662138960) (lf 954846689523875864)) (node (node (lf 1026913085091496068) (lf 8486457137089800208438) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 52232775721031) (lf 3178761) (lf 3490021404)) (node (node (lf 4228259887) (lf 9371927890719907987540) (lf 4228259887) (lf 4228259887)) (lf 696349) (lf 3260743) (lf 1008926169741606940)))) (node (node (node (node (lf 286739) (lf 1144050653250650140) (lf 286739) (lf 286739)) (node (lf 3557072917) (lf 8412724221582542372950) (lf 3557072917) (lf 3557072917)) (lf 1144037465621479638) (lf 3359079)) (node (node (lf 1812127763) (lf 126450682724396) (lf 1812127763) (lf 1812127763)) (node (lf 11953940565910645915652) (lf 666609717644263436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129454243881) (lf 7822176175558769311768)) (node (node (lf 1946378261) (lf 1008926169741606964) (lf 1946378261) (lf 1946378261)) (lf 6376005711) (lf 8523817079) (lf 8855392002071987912728)) (node (node (lf 1384489) (lf 9372026953419035902006) (lf 1384489) (lf 1384489)) (lf 48934106603545) (lf 3326241) (lf 136347495333916))) (node (node (node (lf 10000343173) (lf 1080956277062271016) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 9371972930014716657754) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859683) (lf 3482023)) (node (node (lf 116558232961156) (lf 1117009263874179116) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 8191075026037589147668) (lf 125908377182341) (lf 125908377182341)) (lf 131407411765419) (lf 1008889885857513496)) (node (node (lf 1297089471455625232) (lf 1117018059967332404) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 16175079633) (lf 16577781975) (lf 8486511163792654336024)) (node (node (lf 7046766601) (lf 9150539935839179931724) (lf 7046766601) (lf 7046766601)) (lf 16711885015) (lf 3178801) (lf 123151745237020))) (node (node (node (lf 9740061023700435124228) (lf 8043699242826365239336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1414162721943142426) (lf 9150621013826612281444) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1603338648727339044) (lf 3408255)) (node (node (lf 963870386017198226) (lf 1116992771199516724) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 14027382921) (lf 738675008263716890) (lf 14027382921) (lf 14027382921)) (lf 140203907735783) (lf 819738698957897752)) (node (node (lf 15235113123) (lf 8043699250522946633782) (lf 15235113123) (lf 15235113123)) (lf 48933972254741) (lf 1720444884563640382) (lf 9372062965723380514840)) (node (node (lf 15704875170) (lf 8855473095452583051340) (lf 15704875170) (lf 15704875170)) (lf 122060489244874) (lf 3473723) (lf 1008922871206674460))) (node (node (node (lf 1671309) (lf 8486511172588747358248) (lf 1671309) (lf 1671309)) (node (lf 1597507) (lf 8191327221019652587528) (lf 1597507) (lf 1597507)) (lf 131407143526599) (lf 918817891967795224)) (node (node (lf 119307817394313) (lf 1144026463994478644) (lf 119307817394313) (lf 119307817394313)) (node (lf 129207314784459) (lf 7969786166841337839658) (lf 129207314784459) (lf 129207314784459)) (lf 132507191877809) (lf 7822338305145354944536)) (node (node (lf 56628003282983) (lf 9150548930943806783542) (lf 56628003282983) (lf 56628003282983)) (lf 103367511432038939215151174) (lf 3293449) (lf 119852807585820)) (node (node (lf 7449468971) (lf 8855446078252865290324) (lf 7449468971) (lf 7449468971)) (lf 69825498701915) (lf 3178833) (lf 1117012562409111580)))) (node (node (node (node (lf 1335429) (lf 1026913080728453160) (lf 1335429) (lf 1335429)) (node (lf 4228309015) (lf 9150593984532266614870) (lf 4228309015) (lf 4228309015)) (lf 53332690018385) (lf 3228009)) (node (node (lf 14161191059) (lf 918834384642424876) (lf 14161191059) (lf 14161191059)) (node (lf 117111747289283) (lf 7969732107153134878732) (lf 117111747289283) (lf 117111747289283)) (lf 66527500738601) (lf 8412471985918548705304)) (node (node (lf 1319063) (lf 1080983764853276724) (lf 1319063) (lf 1319063)) (lf 6375989319) (lf 8523800679) (lf 8265105198911463276568)) (node (node (lf 2751782921) (lf 1053958868151468090) (lf 2751782921) (lf 2751782921)) (lf 66526963769429) (lf 3227943) (lf 963870381587218460))) (node (node (node (lf 11074117765) (lf 7822239234749645635624) (lf 11074117765) (lf 11074117765)) (node (lf 3691323417) (lf 9371972933313251541088) (lf 3691323417) (lf 3691323417)) (lf 15504023779) (lf 3473779)) (node (node (lf 10256777027746147745798) (lf 1144037459110920236) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12027664488512300269574) (lf 7969786154746709934100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130857655943338) (lf 83566776451096)) (node (node (lf 1335331) (lf 1117019159478976564) (lf 1335331) (lf 1335331)) (lf 6107619411) (lf 2039929) (lf 8486529178191163850776)) (node (node (lf 97318121808009) (lf 8412697194487219961932) (lf 97318121808009) (lf 97318121808009)) (lf 123709622493337) (lf 3309873) (lf 954875276826345500))) (node (node (node (lf 10268778629) (lf 9150503887250951602216) (lf 10268778629) (lf 10268778629)) (node (lf 1432179320012849198) (lf 9150639029324633423974) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 15369781444) (lf 3539327)) (node (node (lf 48930482233367) (lf 126450682773556) (lf 48930482233367) (lf 48930482233367)) (node (lf 14564237449) (lf 7969876233336327274528) (lf 14564237449) (lf 14564237449)) (lf 139654084813034) (lf 8043600154838469885976)) (node (node (lf 55528357437477) (lf 8633995060882726027318) (lf 55528357437477) (lf 55528357437477)) (lf 117112149942421) (lf 140204243271870) (lf 918826688060915740)) (node (node (lf 26941055131661) (lf 8634040113371674230868) (lf 26941055131661) (lf 26941055131661)) (lf 794715) (lf 3309887) (lf 1080980466318344220))) (node (node (node (lf 385035) (lf 8855464068462118993960) (lf 385035) (lf 385035)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (lf 135805726941351) (lf 1008889885857382424)) (node (node (lf 972861642219094152) (lf 1026937269984591924) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128657491845314) (lf 8781623050071129653290) (lf 128657491845314) (lf 128657491845314)) (lf 16174940336) (lf 8412634115505134338072)) (node (node (lf 88859811084653856798556166) (lf 8412724203990356328502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311441649815) (lf 3244303) (lf 139646432804892)) (node (node (lf 1450033) (lf 9371972926716181774420) (lf 1450033) (lf 1450033)) (lf 12913153249393756520526) (lf 3359063) (lf 1053965465221333020)))) (node (node (node (node (lf 1597603) (lf 918826688061014056) (lf 1597603) (lf 1597603)) (node (lf 100617327796375) (lf 8412724223781565628506) (lf 100617327796375) (lf 100617327796375)) (lf 6510223393) (lf 3441003)) (node (node (lf 46731190542357) (lf 1053942375476805676) (lf 46731190542357) (lf 46731190542357)) (node (lf 15369609413) (lf 7969786150348663422988) (lf 15369609413) (lf 15369609413)) (lf 13282196226605860044840) (lf 9150341748868272947224)) (node (node (lf 1564827) (lf 1035951066443415604) (lf 1564827) (lf 1564827)) (lf 62128917192781) (lf 7986798647) (lf 9371909843336049639448)) (node (node (lf 26940786647049) (lf 1117015860944044090) (lf 26940786647049) (lf 26940786647049)) (lf 12691792317210438565912) (lf 3162411) (lf 1035927976698888220))) (node (node (node (lf 13221798021) (lf 8412535045109425029160) (lf 13221798021) (lf 13221798021)) (node (lf 8120606761) (lf 9371981940512506298464) (lf 8120606761) (lf 8120606761)) (lf 15772475619) (lf 3424633)) (node (node (lf 100615582834835) (lf 954863182198259764) (lf 100615582834835) (lf 100615582834835)) (node (lf 98531217821735768159698950) (lf 8191327227616722354196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574827) (lf 981868287690702872)) (node (node (lf 11208532131) (lf 1144042956669141044) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 16712122584) (lf 8634112137980363456536)) (node (node (lf 96768366002312) (lf 8486511192379956658252) (lf 96768366002312) (lf 96768366002312)) (lf 16711950553) (lf 3424565) (lf 1026932871938015260))) (node (node (node (lf 106507) (lf 9150539916047970631720) (lf 106507) (lf 106507)) (node (lf 17114325175) (lf 9372063010803357253738) (lf 17114325175) (lf 17114325175)) (lf 15369535652) (lf 100059182366731)) (node (node (lf 2214797321) (lf 954875276826345524) (lf 2214797321) (lf 2214797321)) (node (lf 114362498449544) (lf 765702103586127908) (lf 114362498449544) (lf 114362498449544)) (lf 62129856913489) (lf 8633895965198249279512)) (node (node (lf 125905424130211) (lf 7896161326730020814902) (lf 125905424130211) (lf 125905424130211)) (lf 117112082825364) (lf 3187075) (lf 1026913080728420380)) (node (node (lf 1351104630041640972) (lf 8265123246295321624660) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 794709) (lf 3227973) (lf 1008923970718318620))) (node (node (node (lf 2214731785) (lf 9150638995239772962856) (lf 2214731785) (lf 2214731785)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846502) (lf 1080947480969052184)) (node (node (lf 50031738724379) (lf 1117009263874179124) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388872717) (lf 8191327257303536304202) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 9150503878454858579992)) (node (node (lf 100616656707747) (lf 8486529194683838267446) (lf 100616656707747) (lf 100616656707747)) (lf 8191327264458147414166) (lf 3227927) (lf 116553870114844)) (node (node (lf 91882494582086001678942224) (lf 9371981933915436531796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101321435) (lf 3277151) (lf 1035953265466703900))))))
set_option maxRecDepth 524288 in
private def p20166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58a12dc24904b52ede17a82f704f20c2a5dac275176701ac5c6804e976310fc2594baf805201ac5d6cb8d16e92eae27784d49753137c23184c6974f085c05a442b878210aa5d2c21b01692e8e1a083fb079d04ee0ea813b0391168e0f5813d0492086c2d145ab86d202ea23ac4470b5511be23784750a150a0614182810a152d165a28176967f086c59f858102e92e860138050973f0b6407a45a38b46072a5cec52b080215625cdc43908ad12de26684b68c9b00bc3264101849204025c1c4d909ae10fc25c4b7b874a0ce4595422184e20ada10ec221043a142a4e4c1e508ca13842634655887212e2326c0e91391165610c8b96825b10641b4812d0caa02da147c1770b2a16742ee85eb0bb20a3c15c838d093919261b680ba8c8f16dc100464584ee0b1231ac14302d1168e31a85a289c7138c100464188ce09c40354639865e13da0ffc32b09ed07260f181ff039109f613e827b0a1518de0258b47172d08b6086822c8c6b172c5c4458781a62e5a116c08d0b0d08961128503045918c60bd8b6100d518be29d824682d7011c0b5455f8092157a2c3c1ed0b0d175602385d48c4b079c10042bb83e22e0a027c043009d012e021804a80a3010c028410180c204020bac04702e9072603181c88573012415d406b80920ae202fc05f00d50ba603282e8856f012415b42bf80920afa15ec049057905e6023817882fb011c0be4177808e05da0bdc04702f502ee02280ba816f011405b40b9808a02e20e5c06303950bae03282ea8c47190431a46118c8218422fcc6410bf1182632086088b4f19242d346178c72185a310c64516f5176e32286228ba3176c2e845c38bb6170a2d6c5db0b59186e31786208c2718bc309460b8c5e182a30cc64d0c61183e326860e8bb3176430d45fd8bb217f22fac5d90be9180630086188b9318042e445ff8c4a17fa2e3c6250b8d1636312858c8bbb191c2ee45918c8e164227ec63709f918c631884fc973309240f682569713011c5c44b97811e02d602280b4805b00b402e45ab888a008229fc62f0b551496292853e972b079c5b6c08503f9161e03182490b0e040259fc04704362db22c3c58703951696266855a8b0f16942c345d78c02175a2cdc2190b3517560f88249167e096c2cbc5970c72175258dc03116352e4e1958302972300741584b8f85860e0a2bcc089167901ee2bc807a8aff0f042164577865e10b22bac04300f6010c2ba85770c8a18e42b3857f00962e3c05a432589c60c925c7c18f0426061a5c6c5e10acd2e2e32a812e971307ac59f4b878bc617b632385ec96a7010c03d85750c8a159c027800502d5179603d8b53016d013603d85750aee191431c85670bca013400382b6970701845c14b858436166a5c1c08f043616c25c0c2cd01f12dfe021800700992df602180d3016d0e1620d83848ac3010c2b04b7b8aea01ea029c04300a52de603d85750c8a159c027416b82d605da319c6490c6613f25bbc56b0b652dd6021804c9693010c014804c8b37010c5ad86010b3605d4007800516912d6e021856f0b062d6a5b9c54b04b1177e31c85de8bd717642f545898bae18042c44b718282058a1c2c07b064e0e142ba4b6f827e058a2b9c56b0ae52db604780b48b9b19242e6465596aa162a2d2c6250b4918fe31f809d01421f5231fc70d014619f2301c6410c7d15ee2bd807a8bf717ec301865496d7060c1134b698a320fc42a84b678dbe09044654b278412094c126464b8c9a192c5934b5f81d601722cfc6450b3d172e31c85968ad718e42b545b1808a01ec5a980ba8b4319342e541ff8b4216c40ff4b4f960e18122c9c04716bd158e016806c8abf164c2cd855f0ac6159c2f48b4e96cb15dc03d456180f615d42bb855f0ac2159c2f28b4f969e013a5b1c6390bc92d862cd86010bd12d7e09e817696bb011404081a901b201ec2ba85770abe15842b3857f16b7012c00180b48b63191c2d84b59805e01725abcb5300f52d465a8807a96ab18e42bf4b538afe18e42bb4b518af2051405a45b78ac616da5a7c007057115f6322857c969b0114013807f01a62cee025807b1676159a5a2cb450b252d2e32285928bc319142f045818b0218942cc4b49816a012c5a3c57d168b19142b34b438ac6166a5a0c64f0c3b192430e416b8b3601ec2b1857a82cb059400b816a967f04f40ba4b3d83fa01ec2d78b3b8c8a15d259cc03500d92cde09f81868c5b04fc0c445658aca18b259ac50f0a9e2c26584853c9667006400f816296630c741814b2f899e155a596c533018e082c1144b2b853a0d620a4c1490296142a594c0c704552c9e28785508b7b19242de45438a4e150a592c14300412c8e28d8550875f14941d785428c6b18d427e45238a4615022fbc64d0bed16fe32085be964315342738b1f8c9619343134b1d8282073258dc1b700b9274e13f82f0939f09fc17b40e781ce272604880a8938f271c4e48487092627424e4c9d30912273a4e3c9cb139212344e345d38c8a174a0a2c6250b01050e0a181450a152c662918544962f0efc2a34b158a42150a1c2c6450bdd0dfe1c2850106fd2c4e163837e962309e418082f0961f051c0e64b0d8c7a181e3248606961711e45804b098c762c1e326864a960b14142808187090527664ec89ef071a28524ecc391072e2762581c33d067e0082580c1470319) (ReplayFast.packedGroup 6 0x17a2684c3f10a99341e1ef879a9a0b14c41154c4b8682312a681c32d08513406196842499ff0cb42784cfd865613c267dc03700e133e609a8426850f0a141434cf7871a0e5c5074cf5886a13142514cf3865e13c24d2ccf3134a1edc1f087ce934b0f8c1f489a499e70f941ef83e70f7933c63ec83e9135d33be623845699db08d43c94ceb84fe0bca674c2db00660b8a673c38d0fbd284e1c68a1299cb0c041ac833d06760bda624cc49177e3342671c23f0ea9338611a823f1085337e366823b11a1337611d88ca99b708d44c04cd9822a109a66bc2430d993356282847c9957031c6554cd3865210920c8c19108d933462468c5a999f0a7c6264ccd8982123459a4ccb892613a2500c517098215324fcca01098227e2664c1f1032d331e25f84c51475331625f84c513f5330e25f84c512692aae11c88c4869f0d3c5554ca38586328a34dc241047e1a6a660c243105932fe25e89fe997b187c2544cbb98a214f4289890c99730c741854cb7824603d265ac4bf166932ce30d86530a9d2dfe195829f05bd2d5e2608c2495f301145ab4ad7977e316a56ac2390d692af611a8241047e1a2255dc0f505ae03c2557c2350f39148629085588c07180c29e470387221c0a555caad1576106c55f434f87122aac20b842115ae0d3c5574aab95562be420c8ad495570d3c55e841915550e4e243839288d7145c235459b81062dfa0cbc1970b35138e04484e2984f011c6134ad9861e2b6212dc1ed04b52ea618c8ba8967f07c459f4469863211a2312c0850c492dbe0d98b6e978f14ac5e34cb1890e302a17ac2f505e60cec13c835e83bf056c0ef4caf874a0d62656c3b317f931de12f8c7699570ec41bf404d809a00040068bac995307dc0df448581a612125bacb4716e92dbe0188b6e994f06c459b4bb384e20ae25cac1d51729157e5d9855e994b04e40c88174994714ac1a0840706f9328620380b0959700ec0574a9587b22a52145c28b18412a561f383e50f75041e0838a951595147628e85130a32296a02fc70507ba19c2012c02500bd327e3b5877305161db264ec33b07a1326e22180209613143c584854c8dcb1b9436682350e9d32662578c28992f051c0e7405f80fa017c0254c9581be01fc025428d8056112c1464c09981232543b381590ee532560aa81570f0d30263a8875f02b61d4a549c13f03190e4e2188c0b0982302201cc03900d904461c78393072a27c2083c111020e2a4a649c36d016d324622b8c8f8a0a0d7a235c4c108d5164e0f58592991b035c0974c8b8bce2d8c0a28b65001202da644c43708b1321e28284ff070512160f88b848903121427f8480990b143c2a64c8385de12ca640c15b08a52ece0098005176531fe0148b75051a17742b44baf84e22eba05dc17d0b0202ea2f1c5210a81164621b848282bb04e42f185e90b222d0c300815d02f208d424e4b7f8ada179c5bf82b6896312bc258847c8b3703642cd455f8abe05da63ec5050a12054263dc13903e605da63cc27905e131de296855698eb023c05d457b808a15ea143c2870a1531ce12f8b9c98e30a1c1794c6f823a0e025e3c4010746109419c8bc706f931b663683d907ba1f5a636c9e307ce1fb2635c3fd18a931a607e82e707a5319e07f8c3298cb0b9c2514c6398c6319433c80a10fa1319604e80a30e11318e3618787013e23da630c6a500d219aa62fc6dd09121b6a62ec4cf0a52155262dc5110a79316616282e098af10cc2264c558a5a097c2ac4c5389462d042a64c518a1e14f2627c2ef0611313621b8456989714cc1be4c49897a10d42514c47852a0a9c0104b91802a2e42622c3b717ed2d165a2804e9887016c0e04c418bee0dc2597c529165d14960fb81e087570eac2924c3f840613da61ec203099613ca61dc05b01f130e630585c0986f0e8c5f14c358866113a619c1c7049e12942e7c61b0b9d2ed61898bb4952b043454a4c31828e0622617cb49185b2d1c05a4c2b83622dba5c3c13f036206220a6c14d029e142a175c31304ea0afc5c382ea88d311a415e45e5811e1792614c0b105ed309e0f88b6481b7036c05c4ad9882e0fe256bcad7082e108456c4ad795f6106c56b4c258a2e153a611c03100b9192e325863a984310cc2284c1f89d230762b28642975b2eb415b4c1b9516036c539457388f2063202fc57300bd022e045808f14e9179602285e4983300fc0104c17888214c42854c158632118c0354b5796ae02e2609c1b5040930461e08426981f303c6088831092a24ba608c499092620a2607c941105e125c4964c0d8786151a605c431089d3026236860f0c09149e293854081630d041e840ab816200540554c07897e153a602c29f08ad300e14e83609803141422b4bff86762caa5fec33b06b12fee22686090c3d2fe627f845897ef0cec1ad4bf5826a10b25f9c2ef17452fc61d9835a97df0cec1af4bed8872136a1c3c533070d2fae299822897d3080c2794be786720d725f2c2a306c12f8e19c835a97c3080c0ff4bdf87660d625eec2a908b92f6e1f583d097b30bbc1e74bd780b60b925eac533018e0e9c1c04bd38546115a5e8c28908992f3e21e843b00412f3619d83ce97970c745e4c3b308492f1e1638358978b10e422c4bc3840e093a5e0c141039d2efe301861e977b10cc2544bbb808e17a45b18b4316ca002c0bb4bb9802a)) (q (ReplayFast.packedGroup 6 0x145c707865314022d5c1f5825104da1ebc3c2820709fa0ccc1e487e7022a0f42707c4c1090e10c428b861308da05b40dd4e098406382427b4e0d897e2f143fb4e0b891a1fd46268ccf05461ef41f287ce9c13151c16c81c097db080c64484f317da11625a7cb57169e32c2703c82b108308d44204b3d81120c3c59e4e05807e09e2192c08906492de60218b78966f06cc59b428d85f60a32110c3170441053e0e881cd029e12ca701c4af09ad380626684b49bff03e40544dfd840e09326fdc3bb1a2d186610386189a2f0a8c5fe4c7f84e231fa645c47903110e4e28b839289c707a427149df9a2e277a5b9c1f516e505760d2815c96a301145a84bad808a322a2cdc0d30b3605145be801100062eb22f2c0610bc937e60188b249bef09842ac4df588ae34cc6234df3880a10a26f8c3b706b537be1db8cf89973136c2784aeb841a082c21b8dad188e32e46e9464b8c963142572cae50482090c4104ae58d7608fc3474add817e08aa156c2ad1b052b3621d829b08ad02365668ab115ca2bac0468adc9bdb08940d884591bd7141c27f82289bd311dc2854d478a62120a575cae51bd22baa512c03d015928366a38a0d1449286e21e84588a3b147450d4aef82c604fc59441dd838e07724e1c4cb096926be4e189f107c226ba4e1c3df07ca270a570cdeb15de2a7c0ec8ae09bd737ac0ea81db153537ae54b81d715b937a62a58ae681630fac0584de78976094459a4b71887211645b8803f08ad379611b8cd7847a233a5dcc01b177109e613c80208d43335c11f82410d41378e14282f08b1308ac091822684b7141422e410183122ca2046c08d0202162412d4de186da17926efc2490d1537762988cc79ba6142a0e9cdd703a5279e4f38cc69bb708ac04c850a9bb3236c0e3893c9baf073425c4b71887212e45b884589ba7082c6e94dd5824a03e26e9c20d004128361f88a0c9ba30f7c1f089b0868714cc1a1820d0a151c5e063822487df142411343ed87de1c841fa871687971cac1f6871e809b012402642eb87960baa6e7c1271b990e1e0668386812b025404b850a91a30834113483391a208e44194dcd824a089250dc51114352ede5db83069b9708c46e4c2330d3d371e1c1812506f9371624484931269370e2808b2a89530b9c2544dc182b6056440c44a38866128a6dfc53108fd307e25f8c1f18a136f61e085769b3f367c0f0457f865215fa6ddc72d072a283a6dbc3911b6d34fe6dd8d3f118d36ee11a8d189b7325cc11a89109b6f0e7438c4c9b846a090436944418882326a5c9c29d172536d62218181090536ce1c68a1886e317ec1b84cd799ae20ca6d2c1571b4936c611d86c89b5f02cc112457983ce15e2454c391072e22a2620cc410c7536b6298818308820b04241498f846a263a423c833046a211a594c533165136ae11a89229b53016c1704c5d824e31726d3c489092e21ba6d2c4971619368e11a88f4961b14f45868c349a230e6c1c68716998f34444f94a4990a20f6c4334a3f998e28fc52449e787be0f5c4f34715886218ca1f7c3ef07e21c52659ccb31b4310cc2524d9f8b5a18324f1c3df07ae278a6cec1570d0d0a1e14382f69b370a041624d99807e058a598c2e71661365e1e28c5883f307e42744d9587e228026c9c60109393646153845a9b1f0f944e04a3f897a28fa6c6c29f0605362e1f083df11bd30766ab8c1d19a1362616182e29b0f10dc22d4d858a620b0c2414d8382c2117a6c0c235106d35fe11a883c9627045c5894d7d944a0cd44f849898a1e145428889889af710d425e84a49af3145428988c09207240c48d83ed1219240e1f883ef120535ce6b986c89aef09441364d758d8a08ec4644d73847623326b8cd710d820e544824d71873a0e4435e4d6f847223326b6c499092224d26b5c4bf161135a61f083d70de5359e17b83089973058422d406780ce32e26b2c27905e5358e25f8c849a9f08d46a74caf867232ba359c2410d65358612086e49abf0eec1b04d5d8a1e13042468b209ab714c40c1843708fd2dae2988b6a9ab30fd46424d57898212342734d55854631326a9c2410dad35461f88391161125f611a897c8287050c0b14d4f84821b62307c56305bd182e2188cb10c0a182c583860f0c862804235836719a135361dc85469a97352c1ed83d71385352e51283e1137513ee27d82109a9314c4221850a9a8f0fd41f78a169a8b33d451283dd0ff533d61eb83e30fdd2fee2198cf509122fea6a1cd430f0a0f744874d4387ae0f8c3c14d41846a34fe12086da9a7b08d411f883e9a772c3429e44518b7e18241088d2d08a134e6119895a8f3f08d43cf4d37846a34d6120866a9a6710f40af84589a630f843fa4d2f8a5e142a696c28901360d7a695c92507c61e3a694cd290f8e0f843fd4d2987d20f8c4e149bd937a0f841f187be937b26f41f487f2938b34a44e283e90ff934a61f083e30f91273651b83e11399349e10a861f0c2211b2692cd2511ca0fa43c24d2587c20f8c3be4d2391ce0fa43c34d21867600fc68fc03b06bd34762628cf5168230924efc9df07ae0f743e749df93be0f8c3e64ad799ea122456b4d1599ea2d0468a4d1787ce345a68dc3d907ca238a68cc23b0d85345e1ec83df0fcd345626285170a99344e4148239118d34461ec83df144d343e00c805c9a1b0db45464d0b8c02) (ReplayFast.packedGroup 6 0x96012828304fe11e438b818b019a322c00b813a804b11e41418717004a10241164025850611e438b80250712080c27b81ff059e235c5588a65952607021a6cc5f0dc50bfe1a68bea804b0a0c012822d97c2274a0e4c0cd0277374c5f5402588f20a0c38b83411abe136c5ec818f09421374037820309ee0b3416782c7156215cc5498017003604dc57080af05fe034406280f3022a04ec0128a9b14ca2a7c71e8a96804b00945798ad1021a327a012c02514d608b4536402580fa00940e4810d15a52ac60668a678a660e0217fcae105fa04ee55a8a6715622adc545807d02750bf617e82ff0eda02843b342ff813a027c44442fd8d52199c05186a2850711e472982c5050612e4729847909b60b1400f818d0a5a156408d8e4d05fa06c413642fd9ca6393472a8e530406393217dc2fb15720bf454442fb85fe0bec5434e5589ee0b3c0e041cb8492072a729c4791abe136c25c8507029606340668bea9ca3034c05c42b1803e052c22c82b09c9f0db44304e4d991611e400f82c49c970dac05c4e49807a02ba723c1f303362d4a722c1451c8715b40284b4d86362d3232cc4cb0cb1390633d87d301421e2271fc3df07c61d6271ec081027538ee1f383e9135134be19c8d2e98cf081c21a8c669c7304d41364e37853e117a71ac2a308bd04261518d86820f041c0844577876615da719c2a318022f7a718c2a3195d2f961d98be49c5f09ac31c4e2d84be08a262bc2030c71289e0c181be932b0b5c22f47af94f2112c54140c1814a03041d380f68f5326543d783df0f5126561f183e71329267669d8c568ff71f641ef87fa8fe30f8c1ef87d08f5b1fc44ce83e30f591fc61ee83d70f5d10763f883e3144d104e209841d164138ae1f083e90f5d38a620d812e92ff08d44bf471f84821c7a64dc0a31935389e6e28929091a24b2712c23f0d21388e45f823910412aae11f8aaa9c4308fc34b4e1f80aa1ff270ec48d0e71386e3ec80a10f1d38661cb839b0e610fb62eb825887970fb41e587349c2f14c4117424f840e071c1274e15887e134425a4285850a0f3417b4e13812a0082390c72107ba19da708c33b07ab0f541e7c121079d382e15483589abf14ac2068558982f14a4268847e91af0d046f141fd911e235c0e38932833f305c0cf81fc999b0ce429980c707050dc628c83710aa12f5619c8bd4999730dc1d18ca9807a0d625b0c2530412092a4e1c43f13852ab6049809707a12aa62658bb094a708540f8817a949b05ec5b08bb287df14041f7463188ce07c43184881830606ea43dc01f07a20bc2084ca8b15520424556487590ea294c43c8881090e21f243bc8791062056c40c415582aa055c4974875949a21ec43b848d10e921ee244849310f52936248849709322932638c0310285294e6388a53091e293a638c48b092a296260bc027182d06b60d6805296ef0254054414d829a07320fecb7703f9305e0cf804a849b08241264bed846a1b222d1ca8114e629d453d85a314f92f8e11a866897772e2c05a4b5783c608025a7c2d508592cf60a38186815b00bc056471784fe0b120b5c46518f616742ec849a82bb119c0ae806a80272eec035800d002605aa32dc2ef07a9182e1fe83d087e7130c1f9854c8a07024406743c9818e03e21b2c50518e20f521a6c5090a060e0202ac0550f0905b60c1822480ab01543ae816d0ff20d9430587fa82db1ebc10381530eba182c3fd823504821e6c33b865b02da1fcc0af8161069a09441e48613836238321e4c7fb048219dc11a879b044a02fc010843b1be90d36287854f0c9e16f47058211166a0d3404d838907921f3c5f187de82db196c287815302da184c128854f0ca61594665805b1951184e0a9816d0e2e1fd4298849309ba089c283805b037e07dc3094717969e13f412887170fbd05b60b6818307261fd232dc4bb098212fc3fa87f7030614c432cc43f08fd182e293879b0466303433b44fd891a182a1e4c389071a1f3c15181b996060d6202ac75d07921fec5f687f300aa305c3fc8493037207dc27e879b0f0a090433b86138ee21fe43d786130c5213a425d84c10fea060c6df4613840e056c30385bd19020844144809b06a2357c3e744fd879238443fd41b997da1fcc3ae83c9182e1fe427e81b907921e143fd8241199913f63fd84930a1e196c3ae865902da384c0c187f5086213041c9846d0c261844329862b14022d5c6ab84e903ce13f459e4e138ff61e6c708c2350f09333602d8676982f1e141e487fb06cb08d4120879b1c1e19da02acbed0fe61d741e487fb0f0a08d4120879b0cee384c3d782071c22141c59487df09fe089c128822b017e10bc282849306ca1fd46a48c17004201540de43658a1e2d5c666864f0ca218cc308836508d5384e3ae83c917da1fec3c282350f36090433b842f0fe6143c32d865902da060c3fa84891c1e1fe41c984c102b611b430986110ca618ac5008b571aae13a42bcc30f0af138463fc8e0f840638360988bf984ba09b25f6c75d07921fec287854917da1fe47068bf91a66116422f842f0a0e10dc21c843b0fea134c3c2848d15da08d4107879b158a00f40108091045608a40b6825108da3094704c6130ca50f261e487f317f215021e4c3c91c121fe21e4c5230fea121c26083c903ee13a43b886290c0e32c427ec15b0f090f2629187f50862))) (q (q (ReplayFast.packedGroup 6 0x137c544428f80c217942ba836900522a2c110c2c91505085608c812714ee2d34546404f8302005c015805d009e2a141688cb6809f005c0c0805d028e29f454881ef08c20c6402782bd042a048c539421581a200ac53b80b3175a021c5cf8a88809f048c0278a72834b085423c81a4842b0d8c00f82c5034b013c542416788c607d460a800d0ac101ae539802b036a084c0c48461034a017406880f515760b641688a8315122a14138830d00d6179c0a28166834b2a3c01880331b0e00cc01887af14f229cc0158a77036a03540d280570d2d068e0d18a788393020c06f8e28836f0c440438421036e163c2fa832709be2a3a0dbc087084232320cbc02b09be065c0198abb00b9065e5418271139103ae16c8a89005629dc06a8087042e059c5aa858b01d5059e05c80b506da022c077c121151903ae20f812e811306d4136402b951e008c0448a8501d6059c0d98a7900562a24077819682eb085c53940ef81de2a0c0448a8502322a0455a821702e9065e16c8a8a82cf2a3c0448a8501d608545458119150214ec0b3811714e60dac10b8845075e20e20b3ca8f01d60854545853b01122a1415a8a8905aa2a0c011821302ce1ebc0ba8a7316be088c00b854510f2361c0c4417586d616c42c285eb044229b20b3c21301122a1454780eb042a2a2c0118031027e2d7c0b38a73089216c42c1860102d611840c440eb804602ee54781a5035629e453f80311855022604480bb0046046454781a5035629e453f8031170e329c23d82290582374a05dc18f151e03ac61181a514f1022608b8a6d02322a045398089152207d42a580bb02ea171410b85d304b102ee539808902322a04548854b07d602ea044c0230112160c2e481750342322a0bac02302322a0454781b514fe085c0cb8a8b01ba18ba05dc21515160da410a8023023206840c4818708f6157417f88648113046454081150116085c05d402381122a2c011815d85a22a12011cab514f6008c0c78a8f08ce022454582d7150609c408d8a8d062e01ac2f48b430bce051410c8179001e1922044c023031e29ec54780ef15060224542827102322a0408d8117151a29cc18b821b0c6102260ae80890046063c53d8a8f056a2a142d58a7d03d604f408b811b023204545398a8d150229d42d18369043616042ea84a108c2152426d4089811203be16b8a8b151e0b541658a89056a2a12044ca8f14f62a4423281f30046063c0778175151602240db8a7f0a76127c30a8b4b0bb6294c0bb8a81095612841bd4175951e0b641688a8903922a12077ca83151e29ec2328023031e137c2708a8914fe06dc53c87af18f616742f585d902d62a2c077811b151a0b3c18d8a8504e20ada0b5c53b093905761678a88811329e43d7816a804729ec547815d14fe065410a8a8b00462a142d58a7d02ea308c16587af08be02220bac13d03ca2a3c0ca80d101d629cc10c81750b32171c3174023951e065410a8a8b03ca0ad42338a8905aa2a0c01180eb14e60dac10c8a4c80472a3c0ca821515160ad454482d5150609c423381e500ba308c0118a790f5e04e41474215951e03bc16c8c2315120b4453c802b15090576547821505b22a24168815d1509085653d821504d2130a10aca8b151e151c1348a81042a066429d88448987045c112402b80560ad453541a9859a2a220cbc1e705a2298c040819701b206a453d8b5b0bae16dc12c82010a9213745878a7d00c62d742618a9108f213622d8c36b01ba02e22d5c1191502045c0f8811b022a29cc546821b011602ec2c18b43194a2c7453c40bb8b5601161688a8a8017011410d800b16ca16c42e5800f02f9002e004800b017516060be858118e90e161878384902f119c547457183ce188220bc1af00d62e3402943a1895e073a0f6c06303da2d9213ec27d18310ade035846108ce29ec0da8189002e01720d0c13f028e2a3c0a582cb08b61ebc04482cf18260094278408994fa29e453f81d50342205a027c1271a1900ae138830d00560adc08b8a7302363432015c44b005617ac2b885e90c02013c531815d14fe1394044849a809f020c027408996c60c34024808914ca04645b281e71501057615a8a8b05ae2a0c13880ef061a2c6c53c87af005606940ae8a7b036a017400b818908c2361c03588290d2e17a41208d9283930ad454582d7150609c40778a910392137c53f8b1b14f206944e442b595722a7c55b82b5022e29cc08d8a8d082e2a6c2c2853b01ba17f41d04ab7861a2adc15e4ab9861a2a7c15b8ab786d62ad608b8a72953f179c0a28a9b8236046408b8a8d15020454539808b042e1922536c11b151929ae54582d7150529960328a8700c629f40e48467152229ec2578c969393118c3d78c151a16126a46bc0c3045116e61808d6489c70b3c54244ab826e04f40e78a7c86f7272418d812715190c962328e470002002c5a2427594e6306c5c2426f961e29f20e4c1c90356138a0e4c1e9061a16cc2d785b916c6176c2fa8c1517520c94137827509420be41798a86804b009412e81c886f30e6c1ce89e885070ec461d41c988f20a0c27782cf03910a0e23c8c3f031508b61bc837b02910726532818a804b0a0c1168479050609fc38b8d5f09b612ac012845908ae0a9c0e48a92845b11e438b8b7b074a0ce44e98bfd17ee102416582a5155a0f4408a811d1bfd) (ReplayFast.packedGroup 6 0x6c4109857d009e2fe2025c00714c6084c05a8a79004e01442b3857d009a2a04003800314f2012c53f8a8f056a2a345318027030605fc10980b50ba617842be804f14ee01fc0088c9514e615b408e821f04460334061858d0b8e29d46cd81c90c5e091c5cc8a8515122a2c53e831702ce073c54882d3056e2f1427787af1c39013e08b811514e62e5c53a404b800e298c0138213016a020402585670afa01340198a80809b0464091811f14ee0dec53940338102079c0cf81d504dd001e001802b036a2fe2001c0b50006047408b8a7514ee001c53180bb0186017400b818900ba00cc0188a8f1b0e1ebc085875e800f000c08b8a7701be001c001811714ee01fc0218125151a048c54080b5009615b42b7856b0b1a171c2db804d030e2cf409f8a7d14f22e540f68a7f06360c3c1028a9109de2a22026c003022e29dc0928a8d016a084c06680c30d22091c09783f118aa1a82003c003004e00a453c8a83027e06240c38531043e032413e4003816a29cc0038a91009a013c001404d80d62a14079804c80d72a3c05d8213005629dc0038a9114e602d40d0806b14fe02140f484e101aa06bc05c82010b6e160a026ca8f0176084c0158a77000e2a445398319018a01ac53f808503d206bc02640c5800e2a4405a8017027e017406282d9032e2a22001ca73016a298c10a81a700fe000c54581b701b603ae0a2856d00a5001e53980b501d6001c07980d914c503ce539802b01aa29da075ca73016a005c0a5813f01e6017406283b105ae03ac547845b0f5e2182079ca7314c607d45318a730256034c0018a8b01e6068a0fac0d9034f29dc08c8a8102362a3408a8a75016a069c0c3800704262a445cb85830bae2dca0d3ca7702322a0408a8a75016a051c53e824902621a2a001ca63016a01fc06980031522001c09f8a79004e012c2b3857d034e047c0d281ef811602da001ca6301a601fc05a80ef009e07d40008003004e2d4453c81ef163a29f20fac0d3016a013c03f81f50096002461641f5842a010c05a807f009e18dc59d8a7503ea047c54041b794c62a2c0708369151a0ad454741af86c603ac545836b150a0b3c7268a89036e2a42075c2d1150a0db4546812701d62a02062c02b01e902ee05a818b030e2cf459b80170342017454280bb14e600ac55d80f501d60ec45408a8f1b0e049c3d78e4f151902ee53e8123023a049406280ed150229d45468a8b04920d9c42440b581762a3c0d78a62800f06245478c8b150a061c109846104b2001c1478a63056a2a3418b82b714e60db405a42b7862e045c53b807f175e014c541856d05a616340e48a88856b0494093811b14e6004453b428f951e017416b80311b0e1ebc34b4007951e061c0618a73000e0db45468127023629dc1478010800f061c0618a730426062423080b90b0a05142f5856d056a298c028800705710ad60c380c3051f01ac70642598312322c5428187042611845458259018629cc1b580b90b0a05142f5856d05722ecc15e800715060c340288a8905aa298a12ccc8b150a06245478a8b030e084c230828f04b22a34092811b14e629dc008836b1c9601742c280330bd62ecc541425999162a140c3831706ce096434880cd14e50a3e5458123024e29cc1bf8a8d06d21a420d1ca63027e29e401381a3051e2a0408c8123023e049c53b8a7301162a3403f836900962d1c05b428f94c604fc0d1814714fa0a3c53b81151bbe29d2147c25114c604fc0d18a79004e01fc025856d0b1a0a3c5468a8f024a0044539428f883204ba12cc3690312061c645846104262a1405ac0b90b0a17ac05a4217822e038c53b40e19516306c070811714ed085606f8a77022e06a606c8a7281df0c6418881a9150902d61b682bc811f063c0778119023e049c53b8a75151a023c03080d3016a298a077c18f150207d410a802b036a29dc5478a7f01aa13840428217040216cc2d78b550ba62e5c12c8a750a9603ba10aca6301b2298c54081f5034e29dc08a811b14ea2a3418d8215004e29e40d882b5010229fa10ac1150116063c7228ba6834f0044547408f823e049c53a8a8d00c202d45318073011e08540d340b5863606d45478a7f03d2138404286470af5023e0938a8d0636047c53a80610116298c03f80731bc20a3c542407380e62a3a027c4bb0426061c59e818b027e29f453c806303de023c10a804f14c5023e10b8a80809b2eb457c8063001a29f415f84611861004653181af1502085c0478a9114c601fc0268a79004e18dc0258a750ace15a4090857d0bba2a3472880b506c60db41b48011150a2a2c23c82c90e2e0b345418a87051a2a22026c08f1522298c03f8a81056e2a140268053151a159c090857d06f7161c53a408f94c601fc0478a75024201cc0d78a81042e2a04546854b00fe0fb45ad42b7825611e45c3826c809b01fc1b68317009a166c0fa81e715122a4453f84ef03620812047ca8100e6023c54283190569069e09f8a78811f023c540807314c60ad41888a89056e29e401381a7042e18da17fc4e104010ade53182b7042630bc1638a82856f04ac653826c856b023c030821716a101ce531807303de07d453e8a81028e0464091811f024e29dc5398a7501162a340698b1d14f2009c0d3804b0c6e159c2b782130afa18040c68b7d192611841b48a8515160b243d7849b059a)) (q (ReplayFast.packedGroup 6 0x1260038a8504fe000c53d81f103d62a0453e811f024e3262021c0051512000c53d8047150e0bec13983230be617c42f785df0bda188414682e903d629e42508bc114f900a6014800314f607c40b9816f150201cc075804c805311840018a7b00522a2c0708a8f033601ac00080488053001c542800314f60b245478a83033601440148a9116f20036031806500c229f45438a750e2e12bc08f8d5f09b5001e0028a89000629ec186800714e6048c08b8a8114ee07c4043800d14c6205c2af801383362a3a006c00515120c340038a73023a29d4030800314f6011c08b8a77010e048c54081f100f617fc5b28b63024a2a341c284dd00862a2c1b38ad9057a11a42a4846109b22a42003c00515120c340018a7b008e001c545800d14ee021c009836d151a049c0908a8114ea022c0f8821b00c22d945a88b6301a6298c021c2d7151e19045414013800a2a240068a77010e0c340098a81023e29d402180d50bc9010e02180051512003453b80131502049c546841b061a021c2cd8a63000e2a2c0018a7b03e607ac5488a7d05ae0af454185e716c617fc2f983f906460c9c2a482fb09ba380a021c003102e29ea009c0051512003453b830d010e000c53d81f1102e002a006c00515120c340018a7b0046045408d811914c629d45468a8101060db415d4007800a2a24186800314f60dac0038a770046045408c8a6314ea2a0404182ba800f001454480870842035c5c58006800b000c53d8a8f03320012003c0d7000629ec72580c5001900160038a8f000a298c0018a7b002629cc0918a810096294a009c043000a298c0158007002629fc547800314f602cc10c80f5163629e409c804b02f1010e00282d914c5001e2ce85eb151e0014531800314f60b6416782d515162a14541846717660d9c1b580071519004e547800514c600ac53b800314f606540f2808505b20b3c16a8a8b150a2a0c23382710026010c18b859d151a17ac09282b906d629ca025c46709c5001e0928a72800b2a3c0018a7b0336001c03f8a77022e045408c8a7314ea2a0410d8215009e2cfc0a280051c85001e003800314f6066c0258a8508ce004c0f88a8100e603ac062404b842a012a039c119024629dc0698a728097012c5438065000e01ac545807316920882039c065000629ec2b3856b0afa309c5408123023e29cc2ca8a7480d7000c53d819b00222a3402985670ad615f46138a810246047c539836903dd012e0018a7b0336001c16682c701c22a0c02980290ad215bc2ee860100a22a4402481eb03ca29f453f84af00962eaa024c0e1000629ec0238b3b00c229d408e811f009101460cd81f30649012e1618461058e2a0c1668a8b19d60be41948ccf039e05043d7849d19ee0a42003c00314f6066c0258a9100ea00445468317150a001c2b38053059a0382008c00314f60494093811b14e60044540404b80ea01e40018a7b063603bc5468125024e012613a8a80808701e40018a7b08ce0c5c0bd8a8d024a049c539800d84362a02003cb4b0afa01e40018a7b000e11842c9817702f629f409b800f001a29cc10d8a810232049c53b8a8d16fa0da41668a8a801b0494546831507422a1a003c57d0b3e01d40018a7b001a2a040038a8d024a046c5398011890a29da006c1190246047c0938a7714e6022c5468b7d062a0d8c38b8a86800f01d403c800314f60fac18a8a8704fe1c5c1668275023a29d46148c99094229f409e81ca8007001c0018a770056045c0d48a628007001c001812b001a298c0da80d514e6048c136400d81be001e00180b90afa003453f81b503622a3c5318007056a010c0258a81151a15b42b5858d009229dc03f812f00220724208841914e62a24545811d14ea018402884ef152201cc18d8b6480a30cc416682d305f22a1454187af18fd012608b8175009d00360068085010200ce53b802b14c5001e05c857d000e000c091811f018a29cc0458a85011e02dc54881a50ae5003605c85db0afa001c00180b5001a16cc2da856b0c2e16340258a63005606cc53b8a8f14f204bc0248a850066075453e814716022c2c0e7846115221284035808f03d2131c539831b024a2a32024c02b14ee03145408049151a106420d8a8b05b22a22024c125024229cc0458ba68067000c54781b3005602e42ed8007016a00cc230847900d62a440478a73024604945408a8d0a960c6c0f484c88067063400f82c5059e016c16882cb045a2f9c1a786a8801b07dc0038003016a01240068a85038204fc2b98a8f00a22a42006c04914c6012c2b58043017215f400380c51502079c0198a93151e118415a8a8d062e2d9400684168067298c0198a78809302e42be8007000602d401581b314ee2a3c53c8051152202ec53e814716162a1402480c51502073c2578a8700ca0c4c2b840c58246047c0938a730116324c54640b9800e000c05a85670b5e18540258a63005606d40d98a7714fe29e405c8b0114fa02ee0f181d516d902e605a8003151e06d453f802b14ee02140288a91036611840c0847908ee2a14035862516ae2a0453e8123023e049c0e784b114e629d454684a1150e0db4175406b89ca2a2416c82d515161ebc0b5405183d20bfa025ca8f000602d40258a7f03622e8453c404b810206b2003c003000e298c02581b114fe2a3c04080510ace06b2028c0030096) (q (ReplayFast.packedGroup 6 0x9ce49383f5120909c66688bbf1af509be0178e1284b30d041c0424987d21bba123ccf107ce0f943e3406180c219fc05186c8845b08b412386e3071a1b52123c38f073625ba116c6d312be0e544b542238d662252110c8a3112608cc358421f8236156209ec1410279086e1968039860e00e4181417982f22f341dd82f300c60bd210cc3c1065e36f410bc11b084908561778bb084230cfc05442019c1614145ee41f58776300a0f9c3bb17fd07c62658cfc83df031c141401d803a006405741ed83da386c04f809d11fd07b6388868101461b2a0f5c2410e6907a64c983e30f4d079e4cf83e30f6907961f083e90ff1078e3ed83e313e5076e1ef878483af141c1068cee83ab01143d980a3132d073e1a08407194214ac63741cb866e0fd41b741c9814a029c01041378a2e04da096c4870259021e2978086836f146468441b598ba2cba071c3bb01c506be2a984d6835b10fc60b41a9874e33320d1c5370345069e19c8cca834b08346ed41a38a1e14720d0c2351b95067e1058d48833700ec5924199815202ac01e8bfc832f04c41364177865236320b9c31d09d9052e5f0814a82df133c63b415d85ca191417140e3814e0a941ae4045808a24841f1878a808b011458b893c81bf10bc2264045808a046c0b7404581be1b1c0ae80450a7603740718ac682bb04940b7404581be1b1c121882d0476232c0bb815d127605cc02284931256065626b8d5a82e7037c3638243105a08ec4658177127e05bc1f5815d032a24ea06fc173026a037a0cac64b161209442608225030624ca0c6c29306b1037e0b783b71baa0edc02d8177127e143c0b783eb02ba24ec4168499085a0c7416a8d5d16420d6449984bb059e037a0c3cc410a7905ee0c184d482ef05bc1fe891507ba1e2a0bac3b31a2d05be0bd8173031a20b40ba815d127605bc49f8389030e24f460e893302ee1b1c3c583dd122a327408e811f02da33720b9c17311f506360c3893d02ee090c3634187877e05ea0bec2c30a5e0ce41be417b8f160f9c1ee8425122a23ec0bccbfd0b722f320bbc135182105d60b98bcb11f505ce1f3878a82df05bc0b983bf127905ce0b98c55119505ce0b7823b07821b1a0b7c427026a315436388cb0232148411d893c821b04341ac415d82ba0f043638b17127a18e41018cc082bb0cbc0ae842482d704cc214415d865e05ac49e816f084613dc0ae820310590576121815c82df046c216416b877e05ac58a893e82d72c642a48167865e32e20aecdbd0d8d052e602832b1c6e0a7c21e8163006e0c2a0a4c44f1872042a0a2c235130905060a08a59098a29720a0c4bf0982295a09eca5b14c212f452f41398a5e0e0a09bc435098a11b2097c32f078904b62188a011c1211aa095c4d9096504465dc8aca821b109458984268217081c1084105801208aa07bc3e30ed903d60638b3300d6374c57740f3841218ca077c3eb140103ae0ad86070b7a13ec22740e18052141432d40df8a02335206dc507041a082c67740d78676035617783d481a709846af40c5879e041205dce410176027c05186c481771c2c04e88f8817312fc6d040b7899a31da05ac5290ab1023e0e38d7a81130224112408b894a173c125408787622e3a042c01f0399020e6cf844e81030ec46d4407f899a155a03dcaa91386274c25840799bea34cc5e78c471b0501de21b8d9080eb0b0c039c183090101ae01d803101ed0196206838680c7007400c80a880c3018404f80a10f1901863eb809d11f9013e088804f07360e744ea400f801e2a8454c81d51539014e431823d1215013e088804f142d0146194830a809f04441cc89da809b0134399871107161c72026c04d1a221c1a026c3970e05012e11f86c8809314042848228808f1c4411e885e808b24cc246893a8087081c0ad824f038e077c0868210806713fc5e9402b838e2d82014c2ef0971008e3fd83e707c627c2009ca0d0a99004628384ff044d003e0078af103b22b8a007c1db03ae2b7a006c13f170e06c40b28d991899002e09f827c801305240c4400788e611ec285400588e237a2001c55509fe12ca000c005151200a40018a7b00020c3c546800714c6004c0084007800e2a14022800314f600145448001061e2a340938a81024a29cc10d811b14ee048404580290842035c5dd4001800a2a24014802314ee00245408123023e049c539808b151a106c06a800115160da409680b70b0a17f41f3839e80030004531800702b900260028a89005200340008a630012008c53b8007150a000c53d804703e201ec2c6800b14e60494546841b025e0b4410b8a8a8017000c53d8047000a2a24014800903e22d942e58007150a086c0be800f05a22d4406b8a8a801300145448029000e2a140018a7b00c201dc53a811d023e04845398a81151a002c1b480448003008c53b8005151200a40018a7b00560184000800914ea047408f8a731502034c5ba8ba4805700145448029001a000c53d8a8f03362d4c0f88a810246047c0398a7314ea014c2b3857d0b29008e0028a890052000c53d8023022e04645318a7319922a02014c083010e00ca006c461000e2a140028a89000629ec0148a63005629dc16582d1151e2a0c545846508422a440068007150a0014544800314f6011c021871706c6012403d86210bfe17bc19182f913a60f1c20483f71519) (ReplayFast.packedGroup 6 0x106032816f008201ec15d835f17de0ce4207407b808201940b7807b065e0b4c1638bf7024a103c19c813880f70a74020806502de00c42988165050e2fdc03d8bf705260a946e982cd081e0d4c2828bf0859b0b0c6978375190d0a1e020806502de0e941d9840f05260a946e9829d008214c4210843f02420d92020c04106c20a1c14982a5058e0b346a3818507a50b3614982a51ba60974231844080830194143832b00620b3416c82d308ca351c0c2835f00822c0a232c28705a6323a143c465006201940b28531050e2fdc601807b06c20d4e14982a51ba60f4c0a8c18503a20542143c46500ca14c41a98bef08ce2e4c1af8cfd0a12132c143446788ca0d4c5f78031179210066a1824108010c5629b846704860c521a9c53105260a941a98cc688cb09742324315862a1a5a233ce210d851196282835f054a110428384638a62116e0648228880326f46b4840088430cec285441f8eba125c3f94401892e29221f6c2db19d20a4c6ee43d396063772017c2a505ca00bc1b041079bd60f4c23e408d820e02321e9c2cf17010106037816500810dd616180cb06ea33a422043c985ca00b4185438f88e60b8a1a2c34505e604541e942e385c633a402e42ab85560d6c1ac829703910aae19e8b0303920aac1b0437d87d20f6c3e6437199520d6a13fcd0102360df20cdc19b06bd00c60188064835b06b435d839511e106b61c6839b0d7900c61018881144e00c40c18531035a05a20edc33b071d06b6105858881670f9c0ed4065835a12242498065016614dc43a827f06df0ec402d81310791021e149802080cb06b4249849700ca02cc29b841f0586031c0438cab024e0122032c0b3078e1414161806507d902ce0d68537084202cc43a841b1b8a12242498422816706b424b84930166108429b841f092e124c09a857f0ec60fa442a40b3835a124c1b7890906de0e0c0d684930a62060c3648395080210842268093122e02cc4a1825f06e20fbc5f8444d87ce23f21b7c24106dd0dc66d681830a62097c1b883ef11a2066a1b7c383035a124c200853108420f9c387809307ba1c9a059c3370a6202cc1fa850706dd1116120867e84ff09fc3a0442384821d02210c1ad0912124c2108a3b035a124c24483e31011107e20f869c884306b42498423070a0f8c210442584821c3a211c421070606b424b849307c621c2210c1ad092e124c3b18401835a124c1c1867f04821e321c2c92304821cc21b7c50f0a62351c23f82b309760dbc2fd8c8486e70dcc50a83950e610dce1ce83910e350dc60c1837303790a0e200829085030fec625427d80b60fe40de827d00420a0417041ad86e20a0c1b881ad100604d41e0841907ba28aa1b8c48d06e214dc43a81ad070a106e09a83c107ef016c06180f886ff101462a431387820c4a1b8c499035a14dc1b8837f08360fda20fc241181d106e09a83c108320f74434441987fe109a1b8c1ad070610641b8841b07ba244220dc24107ba1c8a20cc5310126105e1b8841707ce23da20bc3e704821c221b8c787048219e2059c3f5066e089c115825101660dc2206c2930391024e1d98bff17ee06640498095087e0d921fcc20d15b90fde60782410d2d0fb61e38075087e135a1c7cd210c690dce6d681830a6201646e98588835b0dcc24c81ad06fe0f8c43641ad871e060c1b981ad07da1ec440083af100e1e1c25f82070ee60f3c0e3842f0022094404543ed87c62474120872d137a0f9c1ee89e903e6287a1e7c53109ae11fa1d7c25f18aa0e7e092816c871f0dcc2468a31091a0eba1c2c737048224a21b9c80307c628ca141c2830e7106b61c281ad07c60dfa0d6c38f091a0e1429c853b035a0e7c3ff88070a6210fc0c183c708fe351c3f084bb05660fc40db86510bf2072c1b7837307c21fa419980b30f7e2f640938224878f060c6c241ad891a06b41d7c3e30ffd0e7e1f18384871709741c5439989b212d21c7c38507c6200a1c5c0c304490e165198499091a21b4518891d04821cb41c1c25d018605b21c0c7f107ce1fca1bfc80309321d7a086c3390746043212cc3fb04b10df6196842c86f7071c659424d84a62c1c2d08b2307d6093407e8c9c8173071c05c436d897e128a03fc4cd00fd0dae2058c548627101467c414d85120c4a03fc14d00fd00a60e1802886d313542ab43678676182c1fe8cd886c72fdc1fe835d955a0662134c5090b11087e134821e869f13542ad40d994e20364564432787fa2f62191c42f19050bde2948df6859709446fe401980da006417b414f829e30d20d6c1830359053e165860c829b053c6f1814c80ff12dc1918e008007133400184b3024e13fc03f432585de047c1e94323888a0bc218dc3fd084d0c6614b8358862f06146df431590f2090441443139a76114a188c09b02910c3e054850906b50c3625e84e6860f320c2828bd885ff181430685a10b5a170c02142fb829a12e217ac2a919210bae1738d1485d310f409f845885a322a4458838d11590236604808c84e7240c139890e859716b40ee42bf80d2000215ec3cd1bc50aee1d98360809f2c0c1af404d809e013215cc1c906b90ade28582b5868e0d1401040e981d22d6210bc21708590a462ac8119084d0a3e1f083e91c3d0a364ec8a47143a0e2c5034283848224b213fc2411b8909d651f8a4083cb07943e283e31381))))) (q (q (q (ReplayFast.packedGroup 6 0xb1e1ef8d8e858b38644f7839d0e1d0b062998439178a2e6c1608d3304f70334702827b05f50a5e1b7803c84df10dc1e340e9991203366998161004100f6002803d019a04041378be505460ecc5ef845f0066142419e8c5916de03a4115428796060a1a080ce310009033600680cd0932124408082cc82330a7c1948177173604464e782da82030334006811905890336006826f022a0b4c163826f007a00141e08297022210ec22a810118b2015c0664101800a10f40804111800a115c01e8111078204d4174411182220a5e137829700090ba65a780fa858f036c0024185826a03ea08cc2af007a00140068c4d052a00fc6e98ccf086e14c40b182e9062e06142c8822716e20b1c237811905e20f3421542e5909a0fa43ac42e387ca1d5a0c2c185079d0b4e12082d2822b20ac246882e807b00f400282a304de045400242d38d32123434e403d801a09bc01e415d878a0572166c23f126900f601e8499092227ec1ef8a3a807b0b34246803d10dd0b3643883df10b90b1624c824300950abe6448004806f3134002400d806e315c0028037065e03b40068cb902662f145b88b3303360bc2006c63901b614c4644825d001a089a143c1c91be1066e1ff8428825f0054157812f02772b3422b850509fe066a01bc005006e0a1c1518079002a34cc58182c5017e04ec1af42c5806e001406d8bd309fe097411442c188720d0a15cc2c505c504e615183bb02710ac621e82a78312004214bc45f08b20a9c066428784de001408a82a3006f001429b80371349033606680bf179d045606d845709fe10f40668123022909be00280db04ba31341538c890a62058c1748226844b27cc1c889dc82a3339c3e7403797c200dc60284ff0a0a0a7c1958e37199e036c082822502a231c4172415182a20f12112c13b05e90546602843b09fe141406583771bf22dfa076c29f17360cac6678cb8806f301421d84ff0a0a0a7c1958e37006e0b945b783f91bf100de6028e37199e03341d88c05087a10ec1958ccf053e02fc076802116fe00dc38b830482770244054803b025d04e656684570a0a10f415c40cd8a0e0332097c45f08b20abc5e741158312089a083c2a91802382a073c2e902c5033627f822b05d20622064c11d07a1031656682a905ea115c21e81c8808333fc020821a815b0f943e0408d87ae0f7c4f0407d87be0f844d4406597260a74024c7170c1e0c2a020c4bb18c900c61dd8bf7081a2ff2013c72d072e1c22012c031137900261208744800f0fa44d34005800e019462b8065000e001410c8026800f0974004800700ca0014020820304da13dc08a811b022e31541128deb0092136c0bf8b0f004a0f446eb8387162201f41af806317c20bc203ec537015604bc026807d01761224631407d84e62afa02ec11b04d901060028009004f0c542448497003320ac12086988013097400280651c1e006462a852d0186373c02480088033006400280651c1e0eec06180491656009a00cc25d000e00140328e0f1c1a04c406184ef044a062400b801b00da02bc55d8018800f0974003403d87be216a003c065000e13c2018c489092e369c1f08852804f26f42448497051e214a003c06509e6080c03280050656001c013822500220fbc08e8125096612d443d81cc804f062461884470969001e03280050656001c29b8031022e059401e8026806301940e880050656001c29b8031007a04740928c9d0656100201ec049044a062400b801b01520d6c169835e8063059403782130156009c08e8125019a0f14026808c804f08940c48017003e0ac402e813b1b2d001e63b8131018637ac0248225031230c400d801f165a12d417983d5018a103c0944005800e0194002802709de3832013c25d000e001429881310186041a003c25d00ca001410c8006803b0edc5fa400780ca001c00284f10186089423c85310452082c1068deb004e0074724826f05bd009e00380050262030c55d80f10ac6006618589a4800f0194002825d018613c411280491bd611e41dd83ec800b00140558018800b0194002832f000a001c0938bc8800f00c40328019000a018c1d98577005e039c0548dd305c6385c19f8006800b009c032832b00ca009c00c80ab09e209740028b3906150016298803d06ae0a5c6e98005044d009e00c80ab004e0b0c0668339074a04e2013c0650a620dd4018804100322d640b7846100c60bcc0a88e110a7601bc0b2840f062a09cc1a2849714de2b9c5528aff058e009c03e8bb515f90106018801916b2010416180c905be2e440564041806200645ac8537050e0f140208b9105c90a1e032803102ca14c41ba801902a209740318b5905ca00f41a980a91ba60e3c0488e1682a30064032853106ea018c179835507aa00c420040ad944a02b416f40c985860e9419c8d890c9a04e2020ca25015a0b9200cc065050e0cac032828700f60104099842907fe2edc00c821a808300c403282870a6e010403d84f102ca097406482c306ca277a064c531078a0b8c1608e4d07920a846e98151045e03240104287859a0194197828686eb270c587865886cb0d042048386859b0b34020803115ca0c5424b83d907ca213a166c287059a01921a2c40f062a09cc57d844b15cd09ce1e5824104e50b361ff807b085204541a283d0850f01044d241518886054203dc4cb09e1) (ReplayFast.packedGroup 6 0x1f421c0ce3b0fa5038e20f80e286f306fc174435384821be2174c0051a7e12241a9823505d10d4e0028d3f0912317c12088c880cb0cac5bd806481c70de420482a308be2f4c21e8505010e038a0b1c12f02c5038e002816301c62af41a9840d10350de604384030701009e1bc8026837f016c0df441f810e136c5f441bf8406070454981be881310244d2440d800a124411f88c88813021c201c32b19710abe157881a8803362c47a83e511c90f3e1e783e307d225421f7c3ef0fb60f943e443ef87ce0fa44d843ed8da60f9c335400b8016258c1f18794870326f424b838107930f8c1f08756870326f424b841f07d22142172c3e707ca1efa0cdc13303350446172823905c5030663086d0810f0e041e48111079a3492040c05b0a5e0ce416180c101c602046da8086879f1e4c1f0879a822304441c083c9079e063c00283cd036a0a3c67643cf87920e0411a83e907c600144a883cd865e0f2e1d9821687930e041bb438f846a0b921c3c20318850e065f08111822235546678377800a0da6172836906ee08d43bf437787d208d446f436987ce0f9411a877c85cb0b944a683e90f290b961f383e50f250b8e17283e705c50d1611a88128223044424b823906890d5e3f8838113d10d16002879d07ce0f8c1ee83e9068a25dc4b9827f12a50446088835684ff0ecc5ff411184fe044411a83658ea60fa440f427f846a1d4c1f383e310420ecc413411184fe044401bc0371c7e21621abc0050eaa0f9c1f183e9068a20f441a83b302230cac14e8b9317fe04421aac15b00d22a5a1a9c23504720aba1a2c00512ca125c41b43438ec20fa4429431787d234c2086c3fb02190c1612086dc85f708d44b342e984761b1216dc2db0f8a0f6c3f642db87d20f744dc42d385a608d46d842d3919a0b2612086e0858f011444888d90056250a15bc40302190ac61f483dd129d0a6614c8235055f08ec34342999036090434442958fd20f6c3df427d87ba26da13dc50f0a9d08be0558000827f09845ce41158146000201bc3e707be1d72006c3e707be1ff2005c3e71a0d0016006852d000a002c01b8439178a2e6c6998115041a142c04c8e2c822b10e413d4037806e002c006852d04be31541b4820300b9039e14c8456807f098c46b4037855e003400580050a5a060c21b81a51b5a0332005c00d04be002c08a8037001a14b459981631ba604fc1134037807e039c006800517360412005c00d022a00dc01f8005052a374c2968bb900150456006825f000a039c157800d178a0416296836881cf00340028115045e00fc073400b8016089a073c0db01ce0412117c00d000a06d413182b108ad04560068005036a1164283843d03120416296825f18aa049411740f181661dfc1f188f481d335b408a406184be0da201ec50702090036002800d007a018407482a317360654078848d0232093e48f83e30f110466151824e81e30014030800d01d21e3471983e3124503a612080e901e21234030803d001a00141518b9b032a040408c867a84ef0fa437c4119891a38cc1f1872e81e3001408c8b9b05460182044c08901e104661208118849f2f7c22f833d03670cfc0664119800a00f4030800d023203a4080867f02020fa437e87410e9a06cc1f1873082030a8c02d83bb18b210ec22b40e98202018601e800d00c209f407488fd091a0adc47c40e9800a09f45cd806104ee1234127803d000a03a413e42b781d2001213ec061007a0034002827d091a0adc0ca88f8856f09f4246806102320f9c3c4427d80c2003447e8277801a01841f3878c849f0a7c1f288e880c3090403040bf838e093c63484a680c30b1c030848d007a001405f8b9b04ee0b4c3854277978a05846998439173614c40c18591059209dc6e9827d056e333c38283db0ddd02fe1638061091a0464385803d000a02fc169c29f13520f8420d89ea817f1234385800504ba02fa163c061058e0b4c0028b9b091a0a7c1f283e70f810b4e002803d01d310e45cd85310306164413b81a501d10b1e0308119007a0b1c246841b07ce19ea166c38d14210b1e0308119091a0a061ef83e70fe902fe22b8079017e37aa030c00500c22e6c0068281053e0a5e4d683e90fad0a0603080051736003414f81d787ca0f9c3e240618482003408c8061007a075c140841b0e1d0a06006803d0502106c3a642818502003401e800503660f9420d86fc836738dc0bb829f06520b9c38b845705be016c0d987470022094468e4281801a00f420d874083af00340eb822b93de0f8c3eb41d7801a075c1ef873083af0034163803d000a38dc14f8d3303ae01e422b80bf09fe184c1154119807a00340ca800480c30a04002803d04de018408c848d11f10a06002803d05820b3403083a901960a0468d4119801a018447e8005001a00f416082cd07ca0f641d480cb050226e2030c241000a003401e826f0582018424682cd052e134c3a2873f097e0ea429d80ab01762b0a065c533023201e4065825880c300f4002800d05820b3414b826f09a6108c29d806085032e8c675828080c30904387874d0e8e13141d480ab00c22b0a166c005007a003413782cd05a6123448f83df11f10b4e47e83df12450b3601e8005052e09bc166848d04821c2c1ef872e859b003414b82410e620f7c387407d80fa26fc1f289ea858f0b1c4f783e11359)) (q (ReplayFast.packedGroup 6 0x36606c80e501ba29a2220c1c7115d0eb61f383d90fdd096629983ad018e09621bec3e107b60fa43f342a186fa0a843db443d8eda0fa445243978f560f744cd42e5872e0fa4172442b8f220f7448d4425884a1e0c1ec877e884b0f9c1ee88f288471e441f38900850b0a74142442187ba0f6c3de441f90a20fa43ae441d8fea0f74510440d8eba0f7443344098f360f744b842db85b60f7c1f387f686ef026c1bb4403943e0f743f943978efa0f6c3c143818fbe0f843dc41c9839223c41c888f486f31e341ee891686ef0a245f742dd8e2e0b721b0c25319690d0e1ee86f2867f19d41ed866e86630bcc334432b87c60f9c383431f8cee0e4433943098d760e5c36043058a02156217dc4bf183e32d46b1857909cd01c61f38070850b0ca45ef8303050a2f2217ac2b10f260f6c3cc42f387ba1afa170c2e10f750a0e2958282839714640e540e78876039a172c3dd11c505460a8839707221f2a16fc6fb07d219f2161c52f05860ce41d28dc685b727b41f187d4859b29141ef8a04859327dc1ef8a36855f10741eb83dd0ff90a561eb83e30fd10a4e14983e707b21e62149c96107ba1e52148c76907c6226a13ec7a107ce25a2115c89907ce1da207cc23901f1063612086d082fb1b640b5c241118905766db8dba828b283c1f187e082471cb41f1867881f3338446640e987820ca40b540cf97da1b82062c0cf0a060cfc1ad40c187662ff45ff8e1105260bca017c3a502f9009609180f8800300040608005005e00942468d74804b000401280051ae50306012800101820014017822b09320aba017c0e9018a00ba060c0e90182000466781190575030600080e9018a00140608493118e00bc68c40c18002009407480c5000a23346d8802f87822fd2003c29507d209f2000c005000e123424c802f108200bc0038493091a00040748005023225fa017c0070926000407483b3018a00bc00280c11a822f9421b803316ed001e11a8005000e030600080e9076603145fa4001800a00040a2848d05f60f9c3cf4007804a0b22000c025000e333c00081d709320b8a038c3e50cdd00060038ccf00ee01c4002815d1a6e02ac1208c9b046a0304000415d80b603a41e0800700ee04d40c28129015d01de0b08076800f00140a284931a7e03a4012813b000d05160748025028a11141f38424828b075c09dc1350afd03a60c680c502760a44151815d091a009400282cd01d2232411d81450d890b3609d8d550523063409d815d0926031401280050a6e24744638c0f04761b0c0a2829d044b0f84473418d8276057424c848d018a0014112818d10820a8c0a282de844b04ec6aa818d800a04ec0ae849309320314112829d1a7e05140c642258a76001409d815d09260314557824100de08d44bb889d12a61b6c034831f07762a8a0b5c29f17ad058e2018397073a1b4a0aec025000a05720a2c3bb17ad034e0a28224818b009406982cd018a0ca40b1816b05b6123424c82e502320d0a062c2cd004a00140ae848d0932124c14880c51a4a333c12740c5800a0bd418b8241060a031411a86dc860b38c41a181010df10bd60028ccf05d308d41e742e58926123406982cd02d6058c01283290a6e271c1ed8a28828b00140a2848919b50b36002813b06520da2150c3dd134504ee01289a5059a04c4667849306ad04be002898109122612069c025000a034c1508329199e38dc14f8457131210bc21d82cd05ea031409d812f00da359c1848aad05ce0fac0ae848d05ca011449c8cc318a50b9600282df846a0c12166c131091a0a0614089eb07c61f4a150c0d3004a0ddc15082db09320b3416f87570f760464170c3d70f790b7e1ed83e10fce04643ad42cd87d20f741f189b50232213a056c3811c7602b215dc2bb0efe0f943be42bb87ce0fa446f4297852e1f541f287c2852f0f9c1f489aa83af075c14b42a185460cec5ef833083930e5c1c6890481a70014069849303920ca4148c2910f0e0f8c48e4291846a09e64bb83e30f39072606984931a46001411a895307d21e72069c0250a6e09e406981c9181d09e601280050652057613c815d1b5509e60ae897881a709e401281e505b60ecc069833b05c20f5213cc02504f20ca40984279852208d413c88ea852300143d183e912b109e61f4878c845735bc41742259b8a24b20e4c025046a00144c084971085063611a883e82f3124c69f416b876614a4202829082c70ca41fe817882bb0f8c3d182350f1904c611583df07ce1fe2094c0fb012203e2071c67907d21bda069c05b00b20b545ef82110575001e069800709260a5a069c1d709260b9201dc2a500760d82027cb03010e02a40108293009d021e1dd835b077606340e44057872e0e444eb4039844a0e5c6d9402580720094071820300ae2f4c27f826100ba37da02bc005010e0de4012c0e300ae00e40128bd3054610f40b1845e804b021c01c8065004900e607180570072052c4d240c985ca001a05ec2cd13d500e6043800506f200e202bc32f080a05aa01cc087007208641744039934a021c0718537065607440698039078a057468782b88073038c1958005010e062c0b282610262034c01c871700ae01b41858bb70816032408180bd025103260578abb04f231f406440578542015c16f44038db20e6c4b142e199d616e417040e3810e059c0714007800e) (ReplayFast.packedGroup 6 0xeec040826900d201bc484818107e200c42078aa48383080c61e84f703760704037888f16020b64570437780c627141898095031e018c628863d051e0d9618c860706ca0f8c17083630ed50d9630388a7136a0d8e075837719010d3618d83e3048219ba18dc2410de90c4e0318d24861f060c134400f961e003a16fcbe9099614dc11a8241069902564d2806385be02540318135061e0edc1028426861f025424d42df8432018a04ac06308360252167c135076e0fda134c05b0379038e09a83f680c7018c07141d785ca08fc120814f8cca0f7434940e386260bc4121836480c702541bf80630482038c34183e90e01038e031824101f6053c07141cd9aae280418e83eb1791053e031824106860c6c1718095000a07640ad81d7071209a413b85310306220404981f7037a07340a7805905be10fc2c481a5061d09a613483e90de213f437e42698cfe13f433941d782b60014628863d0c0e302c13b85310306075a0ecc66707d21a9a0ebc00518a218f43038c8101d60a2404d826906bd018e03188ef07d21e42031c2f101f60254002831b1a460d0c17281d706760e541d98bf101820dc41678063087e07621a1c2bb048201c218dc095056e0ea415d824100be09261fd8341156101c603882490ce10b8e62b83cd05c50c4e11f82410d1a0fa433242d584860e5441142cf98a20b940a3863d17fa10c43038bd0857b2b940d6838d073638920bcc2031101051e47483e90f11025604a831b01f6051c1c7849301f1051e04a831b01f60d74088c17905a5025618d809506860d8c09a8111076e00746f78dd505aa0d6416785010a0a2c1415e847d0906051c1898b828843208c11c88c0871f34f46894111868604421b3c49d103d0d8e14c834386d20d0c19fc135076e0cfa1a2c25103ee38e21a1c34306ce08d436883e90cd50d0e1b382f18d720fa43344283887a0f941f3876a81bf0e24141822c812b025407d806f01be08fc11a8345106a20fc3aa80ef82b601a454c40df812a0a6409a8369003a37bc17280cf876e2ff416a8dd4812b0c6c07d836901de0e241a18389012a2f1c1b180de812b34fc1c4853708ee0d9c067838f0a6a09dc04a80df88f60bc204ac261012a0fac3028b07140102565fb8bfd03320a2406f8094871f043423f40ef86d20c6c1d980ef068704d419fcdef00b63752077c0ef08ee0d8c1b3833f07d20d0a077cc5108fe18ec1b3827704c22c1c07780ce84ef09dc33d4367847609043bc83e9117908b629b81ad046a08b21aec13500b60f0424c433d840604cc239431b98ae086414ccabd0532090c56a42e186fa0b8218cc3d708410c1e19e831885fb0834231426186ba2fda001c2610b4a102c00142b9899a33ca153c1c711a90a5e1c48367063509962448e0684b70f8c3c3420f8ece0fa444341d9867637720ebc8e107d21e020c2c09b1889041621c8c79097100f6282803c81f738d408289a4815f02bc07d4105871e097408241678d360112082c25b1912075c5e2838f0a6e059c0828537071e2f140eb816709a60e240c280ab08e20aec1f78307158a083c57641678712116431c820302ce10ec0c28c730571075e12d81d904ca2f141c7829703ae31dc64484d483af07645e2847103ee075a14bc1d9071e322422c8a1b04060a9a0b3cc8902cd061609a8bf508be0b54250818483b307641e082e3132a07020ecc38f04ba38e42388bc505c606ec0378c9703b1075e14b81d7183e0fba0ecc0ab15ea2ba45538ac103b20bf2171cae505c6090c038449b85c608fc15d43c99a4a08fc1e44407880e3152025c04b0d3903e607c849a894304a4724449f955635fc413449d847222f224dc843046a20ba213c427024e09b212dc2a304b62f7a24ccdd5084d0c6e1c4831b050604d40d6438f893238d41c744999c6a0aea248c41509cd121611a88d4890308d44ac447f85ea11ee11a82e488f325f449344778a6e358466f447589821f02239c26104d904ae177812a88e32f14000446f899633ca15cc389009a0cbc15c41e99c5607a20c3c513030d11b623687ef07b61f1a236c3e907ba26ea20fc75107c6205218fc31f073a11b21e4c3c9083d11b61ca87de866f0cdc38a446b942627b2201c403073a0e4435544038d5e0e54458434f87ae1d6a090c121069d0a5614a8402869f09841a74397901a0f8c521432587ba25d2114c77507c622d201fc52d007d01fe40583e913a1007e2968229024a1562001c00300fe007c27f8e00861b14045f8411f823e04842ac42a1952a0a82042c475010a00820f1c30d16623122006c00d03c50c0e19283e707ba22aa16ec2dd06050bc617883dd0cd60e543cb42f18dae0e544b641cd872e0e5437483dd0cd9007e0e6801f05e10e961d281ce87b314a42688460864f1ab41ee8666864b1db41ec876e860b0ff41938325060911a635783e30ccd119e0e180fd01c1119634083e30e650c1e05684c103ad01461f584bb060d00d601a805088c310fc25a8b0f08fd0f4608183d088af0ad41e844458e8613043a7427585da0f7c13a8a3f088a0b32220ca0308822662176c457198a27e2042c08505d9115e5048cbf14090eb61d689e507ba1f6222ac3e70d01112e1ef8670888f0f741f189b4888b130451c4443839a0e6202fc05f07ce0f6433a42ed85da12e2072c607196103765868c0b0e7d))) (q (q (ReplayFast.packedGroup 6 0x11e206fc01d046a03c40b1801d046a05f402280df0866145429e899d0c7a10940ef81f10c3a0ff407982f70696222404788f881bf007411a809b02c603c419e80df053105f600e823501e2026c0b1801d046a0c142124163803a08d4051890102c60f7c23c41638136028c09d847682430e246e1401d803a04bc0b1809b03e604820b1c01d0015048600e809b02fa04841ce825902c5048600e812f0136002c0be80a308ee035c5b38121161a0f8c148815b0ef104861d28120803b0074126809a8243144c6bc82410da9037e09a832d1be5009609d80df08ed0076051809b004a09a409083b7003a339470841218136028c23b8191024109a612783ed04821de4132c3e7117d093e09d809a804b026c182802506ba11da051c265046a028c1278d4284cb093c051812e84b30e445bd86d4849f026c051824f043708d411d821a849f026c051824d827609341ee8d35039d09366a988c2845b20941ee875284570f7436b421b82760cc210bc293046a10920f4c203065a13d410b84bb02660e246bb8b348327064c1c941df889a1e32051c1e9046a08e40ef80a303ca127a0f4c1df0435033e09a8def019e00720efc0a3013604ec14c40a383be026c0f4821b046a0934022822b06760f54173822d0145093604d82ef1c2208ae11a80f08437026c10d800b045608b61c48bfe8457077c628863d04560a4210dc09b05de384400541e983be026c0f48235045a0a1410d40a398a218f431d861d06da028a10dc24d0712087c10d424d808a1524628863d03e217341b082c6845b07a411a809b05de38445f981f104a6014410dc13b035907c63bd83e711a507a60c781df013607c410d8c510c7a190c31d8565160e07a4115889f1142197c32e82fa845718743038363119a011405c88ba83d3314431e850f04fa08ac58681e902b622fa10dc389043e2ffc10d421f87f6334a0f8c09b05de384404d8bf3043607c4115421b827608b20f8c09b18a2014431e82510b4e07a445f87950482056c07583ed0226149471c41e98c0e0f9c3bc8c8106a203aa0efc09b03be064424f81e9093e0f8c671877883d72b5c12741e9847208d40f2c3e30ea5077e5f0809a80a32cd4028864a839f1de41ee88c280cb07c4032407b81360cb40008497013601ec5f0826483830a9c44641bb8ef6071c3b3412186760ff430582f7024106d61c88b7b121906a63bd87790f061e243c08209066d0646196819a825f10241f1812e831b10341f1834e830b06141eb83dd0ff1061651183e30fd906060c083d707ba1dc20c0c8b307c61dba097c3d70f310396177821a814723641268378813711240c08235079e026c2498181025e120424b8489000208d44aa8c3d1069026e0c0812f0006054c0c680a3030204bc001809b046a2564072895d163a3852072c23501ca225c3c9850f030a18a43278369003a37bc18e83eb09da0d142a84185846a03ac1b481850561028e0c0812f0006054c051818d846a1e4c4ab8897128e03be17f8c348147000c04d8c3d02c9026e0c0812f0006054c072823512aa251c288843118160524302809b01de028a0c0cd25025e22f4031823b0d720cfc15d412f87d204bc0c08235048208fc3358755067e0f3a0c0c23507ca1e52097c779047619a409782390ea60cfc692412f87ca1dfa096c3a304b20fec130411182fe2ca2077c619066637c2069c06903bd028e3c980a3129902d67118caf0841025621886090c220644605406386ce08fc11a8834804b211c11f88328007000c03183c88007018c07d80031379002612086f68007002400183af0012000c0698389012a14a402d8c43043e00946ea80b4812b018c00480d3000606d40778493012a0b12077c0d3000600240318d25071201bc6a7839d072235a46518403063e03bc3784003801203ec088800109261224001812f046a24d2088c00901a604441c8838900c604b418c83e30702073c3dd412d87c20446069838900c6349408888a7137e264c0ad84310292026c18c89a517ee26d2088c0631a4a04441f487708223034c1c4806302b6269418b837d03d210c41888bf681cb08d40c640d3801203ec072800100060f6424980d281cb002403180e5062626941f083e306ca0b8431e82350a7a0f3c28984070701039608880630626039418782e881cb0c4c031812d01ca27044df8cd10c7a0d944d240e5825a0c4c031831703ca0fa462d87710c7a056c072412d870e0446189806302220c6c1f482410ced04461f0834c801f1b0c1ce891c8013018c07d89bd001214ec007409585860dca007c00f00c62712040c1eb124d003e189800f00c6002411a809501020444096826903060f3a096c50f03ca104c1f184748223018c1a640958626003c04a823500c602044e088a7063625440ad8111136613f418789be82232f540d483eb056604b41c189be801f018c0078081070e0d32040c18f00c60a3a007c081040600241ce800f18861a8a040c063111a003e101806f001e06ea004c377000200142498489010204444c78001070e30f40044111928630f449c408186ee1224249800500020204088848100020e1c61e8352822323ac61e88e881030ddc2448493000a025407d8081046a04441c387a3114201bc1dd83548223001400082df022102060008005012a018c07d81c10222389c491878d1122) (ReplayFast.packedGroup 6 0xbbc0b68c0b017501ce33383e70d5101b6628863d0a1e056c0758b0d0c7d019e34183e70e25006e014844900ce0e2400d8165000601b45bd80df04820b52036c03108920594001802918d62ff45fb8e1101ae1a84144830103320b9c0b3842d17f6099c17e8018803700a4018806708920e2400d8035853a021c01a8c0280370e24001803b02d2006c04d80a90619010e19d8bf706e2010a033c44900e6059401480310006022412082430ea6019c00283dd00da31ac0968cbb103a18f430e80c280e700c4044824100e61d9c10783dd04fe222a039c02900620dfc0448241089203e405680e305ca00141bf844901f232ec31d85f7160e190c2b281e906f201cc1ee81cd1226097405a839f03ee09ac0b9842880e71e043c183f50396356450082b3097601cc3c440e3800a0dfc22480f9197618f430e86070676038c0a98d2102d230d4605819f008a035c0a340e38006035c0228e1105ce2b5c5de84a3038e07f425f817911b102b60028089048232ec31e861d005210ac111879107d223bc06b80ad11b9022601480050892022403380dd01c61a842878c51161a18f40b38607089e114c217828902ca000c00b80de81c700a40188c6b01bf053c11f833081bb056c6ce4089811200a401880dd03b209fc19340dd800a314431e86070a1e0dfc06f833102b6061460585010a0a14242c48b0f0306037413b81e90731037e628863d0c3a0cec0c286b70cd20fa435c80c381ae02b60228433038e12a4708408980620dfc0188029000a112411186cd01f21a0c06f83dd0c7a1cac19d8184806300a405180311a8600a4120872107ae0f8c33a40838d82090c413406d904a090c35f403186d600c2033c0670d46090c4084067847e09043424031867600c41c4837117ee00a422480438332006c0b48bff000500fe0c18d0480630cec0148005089200c40b286a10a1e314431e800301ae059c01f8da5030a079441340318052010c03380d700da11a4120803080db0014628863d0c3a143c19d8185008a2c341ea815305ce07ac5de84a302f2071c25f88d880cf00a4021800504462dec06f863d067606140da404380520014224800302a6076c690850d02d2006c054814d17dd00a622480290086059409d8002808700a4021838901c5010e036802906fe0b3c002804318a218f43218303084a181c2b28c8105120a840448c6d1c1a07dc27680670105022609a82031a06049c71c406d805204d40368389083101b60148c6b059e010c036813b057501b6167806d02760a0a036c00518a218f42e686070a1e0b3c0ad80eb19022c342278c0b05120d442178089002e07543ea810f022637f41a28082802f0bbc6278dd7002e01b2044c3830159010e01482cf02760fba014c02901e600a40218055831a08fc6a14043889200a40b28088807f107c11f80318ece0f8c4464029806200a41b7803f05a207240ad8151134a0f8c1f38be113aa276427e8383050100fe4ef803f0712031c1a0840714ce046c0c3403f86d600e2014c031007e277c0028c510c7a181c287818f00520444078804302b601ac02a83e7115901ae1ef80f680872694586844f05b610bc1778dd6805300140c78c510c7a17342de85a70c0e03c44d287a900d601541f388ad02b603ac021844f021e0b6c2178029178501ae4d28c510c762c1c31e86070a1e0f7c1f187cb0eda06dc0ad84bb161a113c19182da807f00c44ef803106d60032018c06b007e00c42a48389031e0a3c06180850555030e22382e0811307cc001403f807e00c6018808582fe0e2a035c44900d602140448d43000a314431e85cd0c0e15240c781810f5a056c0c280eb18160ccc28480c31c3e107408782cb16d5030e0028c510c762c1c1f183d70fba04843f54089810a02240f98d2481130014628863d0a92063c14781f306c902160d3803f855e31dc12f8c55023609b41c580c3007e080c0bf81b102f602241068003014e02120d3c44900d60dac0d381b5924e06a61f18790834f069c3bb83e3116d069e19d8005030a18f429e85130fca0f8c50c408382b6078404185a909f2180a090c1830241061e0f7803881f3069c61b80a9003605a407c41858c0e03ac6968c8082db14c421f809b1bad058e49383df12010446105811080d72dec19c83a7018e14cc001806b0c6904860028b6907e209446d78186822f330c02240f996f6000a00cc019048608fc362404b8096090c120882e81e700dc11f80f081bf14f465d85130e3d02d6136811702d9028e07882410656112c33b405f80be0904212409b841605fc2c4408796560844601407b9606021a032c26308b5015e02b846a804b0c241cd839d11e90076012809b003a0004249806505a604ec0f98184804b01ec11a802501e101ee0058025803a124c01280f906ba0b4a012c07b003b037c1c4801d046a028c04d802501e6058c09080b50352016c6fb811b1ba906a65bd8d70816b0d2424f8391053a02d20becbe10531058e04d8235052e086a079c09b01e606d423c402581be007411a809b0146009407840f3849e11da06fc01d046a145404d80df01e614f431e861d1a860cec06b804507aa0b9c5de81bb07c60702079c0df01360a1400e8235013603cc06f823b0a2a14f431e8305178e0f640d483dd0d7e10146f740f381be007411a80a308ee1e4421583e3019e)) (q (ReplayFast.packedGroup 6 0x30cc30f861b01fa188c3298e31066635f45ed8a00802700a42938017002628d2030c08f1af6071412b40139496285c28c8a47124a22d40878a43133e081c0098a3d199e35544d74013897e10d40478c330c3e186c07e86230ca60ccc5008bdb002500a62938017005224bc06d807900c214b4032402980c214b401480db00ca01e2014c0290a4e005c45c8017016e31542058a2c80c300a4030806780f200546998be904062f8407b825d04da019c08d8b9b020a040c22b40618052149c00b8be107c2272a014c029013202c42938017125e09bc1608060816302642938029002e24bc1378937058225144a0818f0a2e011425e88930cc2198c10982451bb2236c2e28d7b0c3618743298629184a0fcc12a862103f602c204cc0290a4e039c160826f0132018629980608133149c01480e701320f7c7188a0681330b041ef8e311406266450588af013227f2058c32109d5026621a85170982081c0478c330c3603f43298cf501621532014c02901aa03fa01fc03f044e033404c821c805303fc293810b005214c41878dad03060fe4066402980ee040409e83df0052281c45789db13fa266450181b71682023a080cbc50872057c2214077820238d46d68077086e057c1e9410b821601341e2810f032a04f426983df135e110471b8bc115ed043e5e2843902be01e4221853103060692085c2a3173635541eb83e30fde202c3f183e3101e0e5c70883f105d503fe29380e7802e0f8c4024083810608fc1208694804334cc15680e700410286050893081f310e409540f783a212b41d081d280bb080c12f805d18a902de00b8c7702de02dc4d084bb100a293c6338a5081df224c11e86b081a70cec06940eb925e08f439d40bf98a218f430e85cd017d0396049827481ab315412f80d481bf1cbc120891e817f35ac25f83eb017d035e28985111421035608d81251bda2fe2069cd210285030618382010366382a05ac0171009002600489ca81431cf41208a54812710e46414041963e07e200dc0e7178a03541a380cc802f010400b821900360104048c2051c19013e0278022802f005c2938023002e149c020804f9a8a07cc69440418082013c293801700e101ce1ee8918809f030405a40418122006c293801701ae013c020823d02b2122c0d586b10e8611bc3a486ed03ba16a42df810b079a07b2020c69f079a217c05080410572220c40c815b109601cc085887d0b760cbc21885170c320cd40cd886a808321fc4258819038e10cc0ad8765013a042c2e0853f0c36034c020885680e714c41ba404f81ae149c0488017009e08f40ac807301be07b404986ec81bf035c060c3cd012101ce03986b081270524218846f0e85013e293801b002e1d9440c869f013a013c40c815b10960524218846f10f901ce03986ec809f21fc027884a8123149c00b80c1012202ac0f680170a4e006c4188449181e059444981571565024606f8527002e030400d878f1062112460781651126055c04889450a5a31ac48c811f11b603fc5674091802e149c4a0801b10621e3c04889370a620f74049891881bf005c2938d2b0183030411e8527002e1a0406f80e387ce1c4206fc527018208f400b80d7014a037c1bf874e81bf08f429380170d0202443a183dd0a62024c39440d7818208f4293801708c90306293801b002e030c00d80170a4e03043b283e907ba215c5ff886a8183149c06b8017018201c603888fe81af030406b80170a4e08f406ec4550e21035e00d8527002e0304061c85f07ce1d92060c3b3016902ee42f83df10e502d605a80170a4e34ac11e8464816b149c00d8017014f21cc1f18764814b250411e874a812b249411e87328123125428b84c1012a18ac274819d032501ae03588ad07ce1dc2044c62d0b11021606e868502b21a8a00fc20b003d01ce3a4804f0d0101c61f3878e80cf080c05a84db09e501466d685310136060c0388b03004205a403381bd06b60b5c1af401b8036149c00b83ad002e01cc02882468053292c1ef8a0a803700a400d8085002e0304142846c8037149c00b8d450052005c6958397003608a2014c017005201cc293824700a20eb2039c527004500a60398029010b0ed42a140298052005c0428035876600d2042c46d07660ffc1304073802e149c6a280d71a5100be0c183c700ea00bc21f81af002101c60c1853100b20a942c481bd0a12347a036c73307be1c42033c20d012200fa014c41b0051013e0ad80ee806325042438936805300a42938017004500a61678029014a029c042804e805307d401480171a5100a61de8542803710cc0ad833b07aa079c1738207038e114465e4017803600a402f80170712006c0188029049206b4120801b005200c403880518652066a00bc01b0052017c002802900a200c463586a118a218f4303850f003611240b2800315ca0f9c6048b0d08a6113c0b38289085e005a028c01b0052017c00d803100520014635805100ce090421182bb018631445f9863d008a07c430e80ba80cf01c40338073015a2fcc03640518062006c01480890482030c0028c6b197618f430e82bb084607c402880bb0089030e3b383e7111102ee15d80b90322077a028cc6b000a039402882ef02da09440958deb0a0a047432d408998d601c40338073011202b633483e70d7502260028c510c7a181c036815b01d6) (q (ReplayFast.packedGroup 6 0x1de2026c09f013a22fa025c00505321b2c0d086e28093001435a804b0a46012436286c303fe080c04281650d0e122c0b88036809700140be86ca8093150427f8c048063389c018403783162b6a015c8f5005600144b18233181a1c1a015c9f1000a368c4b14013924a004c4394029815602a404b835880472f141778028801b12fc125808b0ba213e432b8c0680170034098800b097603c40248be9006d003600584bb004600344d289df098212fc140821505b5002e002802b06ae008c006800b00960b6c03587a90a36094c1bd404b800a008c00689df001626943d4851b04a6153c32785cd16c2119c593402b800a002c011800d0a36277c4d2806b0f52094c025854f0c9e17345b08b270056070c07e80e105b5012e4d289df01e2008c0068005001612ec04982db097e04c45f48231006d012600282310015008e0788005001608d42f18022808f102c1e840439016010c1f18a3c808701fc0028987126e08cc09d874280830014119896a807f001469f4031806224ba01ec98d003a260201cc877007205546e08892807321e40aa88b8806721146e48830805f2f8c3354027800a007200fc3e712d500664c5801712b6009c4c180b9003e187c1f083db0c1225ec00c8974802f005c3d24029963a1952013c3e112f60f94719896a802f005c4ba83e707c625ac13f897a803f056c4674019851630844b582891959005e1ee87a4802708c44bd40118cca0f9c34740099c6e03ea003c3b7050e2c0c14d8358800b001c002800904320242003c00908360016004837f0012004400282e3002e00440038315029600160088007001200140098017062a05d41a14013800e00440eb80058012007c00283a9043d001600f80170022001c18a800900961a84287800500260af4667829f003203e4013816680270aa465640078022004c1a180090022004c0038119002e00a406440078022017c00480130232005c0034013801200bc0098009001e00be00b8011082e004400f800900530ecc021401f8022002402f801b86520f2a008c0110012086400f40118022149c00d80dd018608f4038401b8012006c2bb801f8036004412e820504d9006e099800880270ea40654011801200441d580130752046412483ac8027002400883ab002e201415b83e713e9004600480110a4e0464123800f999e003a008c009002e149c40283e707ba0fa44fa8a2d04fe272a007c32902ee0a7c024400980260044004800f01e637ec02a400f801e004e0088009002e0c5404180db00660f7c5724011802600242938017002228d4014801b003d004600980090a4e005c1ef802f002200e471888fe803f007c4d74039802238c4023401f853e333c29980c7076200f407a845c8027149c02780130012149c00b801101b6007c07689af0067355471a8bd309fe0222009c013005f149c00b8033005e28d2019c3e3016a00be011801b9bf63512009c0090a4e00a41ef8013017601b411e88fe8027149c00480170022004c2988ccf0212034c6a54013802e149c00480110052007c009801b014e0294077802f047a34aa017c4450e8606dc247804080530254439401f84be315400f8dcd031231346448bb9188d006e029871c8027220c4a2823d0e9d00460758878801300440048013002e0174033891d0482383c396401180360044009836f1c62028a008c0090026006c00880d7000a063c293821301aa00a403b802f04ea00fc29e8039051a0b4402b80330c5218ac313861d0c222c1c13d80bd026e35ec0308597171100fe03b801101aa00bc13a86430aca04c4019c00509d207dc706402f97360a7c4d2402981aa035c002808101be0e140148389009a00cc71a82a3013605840dc40298a7a18ec5838a0107d609cc03c8aad01460a8c5f7401b8012005c009891d04821cb4007c017137a003c14a40098012035400b825b0026005c12089bd052a048c007c1f306ad002600480670012004c002800f00220b041b78e3100360f8c0b182410d05006e287801b022e009429e8b090c86159424883df11f9006e287824107be1b9c17686a90e1e1c3438581c7082609c2007c00f0352004c00480110346003c002824107c60f7c34180771412279c6e889ff00360a7c1668039004f14f4321856503c5003e00980090022001400783e3004e2e6c08b8d510f01009e14f82a3080100462988dad199e2bac0c18437007e03ea007c013048200241f183df001e19cc03b87ca801f0f841ef83e300260024002839107e22c24007867f00ee278c4d680f904e9003e1c8800507e22c2425d83e107ae35ac260800f00ee0234072807c801f1cfc392801b0df1002600b800f17c2080c2938e0d00120892007c013000a149c00b802906de02840078183005e0f1c03a80271bce0042007c017000a0144496800f1252130460e84151611014612083df0e122dec004c3e1001100a600980290706005c02883d7139a0b240f98a2e80a3005c1f181450ffe001400b839107e22c2426088028053004c0028527002e02840ae850f0a7a18ec5838029125a241c6ca83f1036e24a425d853108c2358c0224029802e090439c87191b2a0f7c39b80510e11004e00985270052005c06a8a348027149c00b8029146a019c2938029149622d44928017146a291c009826f058228f40a08a43133e10d428b8207011e) (ReplayFast.packedGroup 6 0x300162c5c00040039a9a0006007800307d20024000800d002a0cfc0024003800e00040048019067e000a003c00d000d0006000800f802a04ec004c00b00260022000c001048d00260008d28800f00043b2400590ae00060038235001e002400c8025000a0044000835d005900461f18008801f001c11a8019004a04ec00e4007804e00140038279000a009c0038017001204ec1f48952800f003c29b80070029003e004801107ce003a008c0050022004c6fd82f48013001400d802f004e1e740068755000f00240af816100b6007c09a83c1000e00aa00fc07b0015006e00c8235004a003401387530f0e006c3be80e9003b004c005401b846a009c3c3800d0ea600240b0815f0032009403d82f90575004e6a6801b0026041a00dc021002e0eec00d801f0042007401180c10069008e0138294803b007c1eb801c8043006c6a2801f80262ffa00ec005003a00c40118031003a007c4dd813b1a89007e018801d07d21fba00ec217003a04bc11a80210f05007600e8be505460ecc00f803b00520d7401e40318a8e0ee41df800a805f0064017402b825202ba00ac0190005004e00c80148023003400c8010801b00ac11c800d002634ac01b802b046e00340128031031e00cc6f74037805608dc0068025047230340058135078210643c783dd007d00c6006802b047200c42918237004a08640274031805608dc0068025006208e40c78005181a24bc021848b02e2059401c8036806300ac11b800d004a00ac11c800d181a04e447f800d006202ca015c00d000a0064012802b181a233a015c005001a1de40c7802b005b0fa4031402b800a00343bc8019004a04ec010c3e30001004e00680190041003611f801304620032009c005046208f4371818f0056004c1eb800b008200b2015c231000a00ac4b5823d0dc604ec1f2895a8057063c11880050f4a08f4371804107ba00aa020c231000a033c0f983ce8067049c019403f805a08dc1188025005a08e41188c0d123100b6002800d12ea08fc461400d981a003200ec01d1b71000e006802d000500ae015886a807b001401e8239047e073a01ec005045a08d441d83dd0ea900ae002802b12e900ce102819680470064001c00308c900862a383c30049006601180190a8e10440104023804608cc00c8b170001008e068800c801f008c00788208047001411f8239117d007e10080fa802300446a6801f0d3d003e0028d80800300040078924800300fc446803d0002011400288c504761b0424f891f004606fc4914023804600ca01ec027007a247201fc041007d00f601e8b9a808300f4626403f804e247201ec785053e0fa44724035800a127a007cc0d001d00ce46a8035133e30340194035800a12144a440338dd600141198948802b00541dc83b30776119200ac3b307720eec00a83bb07c6009400282350cd500b611a8024803f14dc00f402580661b2401a86cb005a1b0c01282f0806b3534056403380621b041f18668805b112400b40258066333c3628511004a14f43218565053e2e6c0f18044804b00b45bd8003004900b61c4829f199e35c40d683290616046401682dc8067123424986c5199e1b0a018ce2f1b7a000a015c2311231007e02580d1003d008e0e382090a3e10d425e808f1a4e022a00cc0d100060034119823b1a55003e0068003001e0054119823b1249005600287331a9e1b02007c5470772003400a823300061c1c11885e3001d005600186c1001a151c11b85e30032003e1f38e1e801b000c002800f002a008c006897a804700140b540218772002a00cc3b90055005e002801d1a7d0056001800b001e35341f18050801f001400186d907c619aa006cd4d0016000e0018017001a2c5c340400d962e005c00183e90dfe006c001801701c5000e29b8005003a005c025803f001a08d400780030da233ec63081190cd602ac08a86d2801f003400b8005046a19ac00e803f0a6e012c5f080150dca08ac36786a50dc2008c36f8001017e0e2410f800e802b001400e8031007d0036002801d007e14dc00b804b0cd200640108d33001a00541794031827e003a00ac015056a011a006c0050d6a1adc10486a300921b2429b86e504a60f7435f8023008a071c006401985e2005e00b83ab00a20064120823b000a09940188019802e0eac0288019006604340394033802e0eac01a80508033005c1d58033000a005c1d5823312960144110801f17c200644c6403587ce00d200cc005027e264400c8bf3064900d602088fe80670014110805100de00d40348032806b001469c88ec80670adc0f6822e803f001414c8de5000a0a640194017802e007c58b823300a2015401a8b17002e08cc00f805300a1005e00f8b1700a200141f4801712b5007e00f8b1700a2001400e8241047600c446380ab009a32246678885117a33ec15f403184760904002801d05320464463401f800a00c402b801f003a0904463803d023222fa01ecb1707ce014200fcb17000a00c4028801f162e014402b80050062010c1d9811918ae03144c1803d090e036402c808707d2256a02bc031162e001414c8cd7108900c658b8233047608dc4188b17047608cc028803100ab0f9c47f4031847608cc58b8051000a0ecc08c8c57018a00c406c8059010e014e1f488ec80a30144119823b0f1d014600287a50482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20166 : (runProg 6 (evenMask 217) (s20166,get4 s20166 0) p20166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h46 h64 h79 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s20166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5043 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1207 u32 32),Z5783,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2433,Z3756⟩,⟨⟨(R u7 Z340 7),Z5190,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1700 65),Z6892,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2662 u116 116),(R Z4749 u78 78)⟩,⟨⟨(R Z620 u15 15),(R Z5381 u90 90),(R Z620 u15 15),(R Z620 u15 15)⟩,Z1951,(R u121 Z2956 121),Z4858⟩,⟨⟨Z947,Z5496,Z947,Z947⟩,Z2238,Z3427,(R (R Z4943 u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5078 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1386,Z5818,Z1386,Z1386⟩,Z2472,Z3806⟩,⟨⟨Z456,(R Z5219 u86 86),Z456,Z456⟩,⟨(R u100 Z1751 100),(R Z6990 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2719,Z4767⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5399 u90 90),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,Z2050,(R u121 Z3045 121),Z4876⟩,⟨⟨Z983,(R Z5575 u93 93),Z983,Z983⟩,(R Z2267 u36 36),Z3519,(R Z4962 u78 78)⟩⟩,⟨⟨⟨Z87,Z5097,Z87,Z87⟩,⟨(R u28 Z1410 28),Z5847,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2547 121),Z3861⟩,⟨⟨Z523,(R Z5318 u90 90),Z523,Z523⟩,⟨(R u100 Z1794 100),(R Z7168 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2830,(R Z4792 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5415 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2121 121),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z4895⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5735,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u100 Z2286 100),Z3568,(R Z5007 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5159,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5872,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,Z2613,(R Z4305 u90 90)⟩,⟨⟨Z564,(R Z5364 u90 90),Z564,Z564⟩,⟨(R (R u100 Z1868 100) u116 116),Z7518,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2885,Z4810⟩,⟨⟨Z906,Z5465,Z906,Z906⟩,(R (R Z2188 u110 110) u122 122),Z3322,(R Z4916 u78 78)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5763,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u62 (R u46 Z2362 46) 62),Z3642,(R Z5023 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5048 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1248 57),Z5787,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u79 Z2440 79),Z3778⟩,⟨⟨(R u7 Z344 7),(R (R Z5198 u86 86) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,Z2668,Z4753⟩,⟨⟨Z654,(R Z5387 u90 90),Z654,Z654⟩,(R (R Z1975 u110 110) u118 118),(R u121 Z2963 121),Z4862⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5502,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2242,Z3447,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5082 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1390 u92 92),Z5823,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2504 u110 110) u128 128),Z3827⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5268 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1755,Z7064,Z1755,Z1755⟩,(R (R Z2744 u54 54) u61 61),(R Z4774 u86 86)⟩,⟨⟨(R u79 Z754 79),(R Z5403 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u100 Z2067 100),(R u121 Z3055 121),Z4881⟩,⟨⟨(R u28 Z987 28),Z5712,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2273 100),Z3530,(R (R Z4969 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5106 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,Z5851,Z1461,Z1461⟩,Z2560,Z3875⟩,⟨⟨(R u79 Z531 79),(R Z5322 u90 90),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u100 Z1846 100),(R Z7288 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2850,(R Z4796 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5424 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2136,Z3211,Z4899⟩,⟨⟨Z1046,Z5740,Z1046,Z1046⟩,(R u46 Z2296 46),Z3586,(R Z5011 u78 78)⟩⟩,⟨⟨⟨Z267,Z5166,Z267,Z267⟩,⟨(R u96 Z1640 96),(R Z6762 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2632,(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z574,(R Z5368 u90 90),Z574,Z574⟩,⟨Z1894,(R Z7562 u116 116),Z1894,Z1894⟩,(R (R Z2900 u54 54) u64 64),(R Z4818 u93 93)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5469,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2196,Z3352,(R (R Z4922 u78 78) u86 86)⟩,⟨⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u46 Z2368 46) 62),Z3649,(R Z5030 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5057 u86 86) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5797,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2454,Z3787⟩,⟨⟨(R u65 Z415 65),(R (R Z5205 u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1738 u36 36),Z6900,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2675,Z4759⟩,⟨⟨Z663,(R Z5391 u90 90),Z663,Z663⟩,(R u7 Z1987 7),(R u57 Z3020 57),Z4866⟩,⟨⟨(R u28 Z972 28),Z5508,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2248,Z3489,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5086 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1396 28),Z5838,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5278 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1763,Z7091,Z1763,Z1763⟩,Z2764,(R Z4782 u86 86)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5407 u90 90),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R (R Z2080 u72 72) u103 103),(R u121 Z3059 121),Z4886⟩,⟨⟨Z997,Z5716,Z997,Z997⟩,(R u100 Z2277 100),Z3546,(R (R Z4973 u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5141,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,(R (R Z2585 u54 54) u58 58),Z3883⟩,⟨⟨Z546,(R Z5326 u90 90),Z546,Z546⟩,⟨(R u100 Z1853 100),Z7339,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2862,Z4802⟩,⟨⟨Z859,Z5457,Z859,Z859⟩,(R u46 Z2154 46),(R (R Z3234 u61 61) u64 64),(R (R Z4904 u78 78) u86 86)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),Z5745,(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93)⟩,(R (R Z2344 u110 110) u125 125),Z3596,(R Z5015 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z5175,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R u1 Z1663 1),(R Z6879 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,(R Z4741 u78 78)⟩,⟨⟨(R Z593 u92 92),(R Z5373 u90 90),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7641 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4850⟩,⟨⟨Z926,Z5481,Z926,Z926⟩,Z2212,Z3359,(R (R Z4930 u78 78) u86 86)⟩,⟨⟨(R u7 Z1146 7),Z5772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2407,Z3690,(R Z5035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5071 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1349 28),Z5801,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2461,Z3799⟩,⟨⟨(R u65 Z428 65),(R Z5212 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R Z6957 u116 116),Z1744,Z1744⟩,Z2684,Z4763⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5395 u90 90),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R u7 Z1996 7),(R u57 Z3030 57),Z4870⟩,⟨⟨(R u28 Z979 28),(R Z5549 u93 93),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2255,Z3503,(R Z4958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5093,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1403 28),Z5843,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u121 Z2538 121),Z3854⟩,⟨⟨(R Z518 u15 15),(R Z5301 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1788 u36 36),Z7158,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2770 u118 118) u125 125),(R Z4788 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5411 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2112 121),(R u28 Z3080 28),Z4891⟩,⟨⟨(R Z1017 u92 92),Z5729,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2282 100),Z3551,(R Z5003 u78 78)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5150,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5866,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4093 u78 78)⟩,⟨⟨(R u28 Z554 28),(R (R Z5337 u90 90) u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1862 100),Z7465,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z2876 u87 87) u103 103),Z4806⟩,⟨⟨Z879,Z5461,Z879,Z879⟩,(R (R Z2183 u110 110) u122 122),(R (R Z3260 u125 125) u128 128),(R Z4911 u78 78)⟩,⟨⟨Z1082,Z5758,Z1082,Z1082⟩,(R u62 (R u46 Z2354 46) 62),Z3613,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5181,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R Z4745 u78 78)⟩,⟨⟨(R Z597 u92 92),(R Z5377 u90 90),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1924,Z7809,Z1924,Z1924⟩,(R u57 Z2939 57),Z4854⟩,⟨⟨Z941,Z5491,Z941,Z941⟩,Z2226,Z3386,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨Z1195,Z5779,Z1195,Z1195⟩,(R Z2426 u15 15),Z3719,(R Z5039 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5044 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1226 96),Z5784,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u79 Z2434 79),Z3763⟩,⟨⟨(R u7 Z341 7),Z5192,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1701 65),Z6893,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u116 116),(R Z4750 u78 78)⟩,⟨⟨(R u79 Z638 79),(R Z5382 u90 90),(R u79 Z638 79),(R u79 Z638 79)⟩,(R (R Z1971 u110 110) u118 118),(R u121 Z2957 121),Z4859⟩,⟨⟨Z952,Z5497,Z952,Z952⟩,Z2239,Z3428,(R (R Z4944 u78 78) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5079 u90 90),Z35,Z35⟩,⟨Z1387,Z5820,Z1387,Z1387⟩,Z2487,Z3818⟩,⟨⟨Z459,(R Z5220 u86 86),Z459,Z459⟩,⟨(R u100 Z1752 100),Z7027,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5400 u90 90),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R Z2052 u36 36),(R u121 Z3046 121),Z4877⟩,⟨⟨(R u28 Z984 28),Z5709,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2269,Z3521,(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1414 28),Z5848,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2548 121),Z3862⟩,⟨⟨(R u79 Z525 79),(R Z5319 u90 90),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u100 Z1799 100),Z7169,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2833,(R Z4793 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5416 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2125 121),(R (R (R Z3120 u92 92) u122 122) u128 128),Z4896⟩,⟨⟨Z1023,Z5736,Z1023,Z1023⟩,(R u100 Z2288 100),Z3570,(R Z5008 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5163,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u79 Z1598 79),Z6713,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2619,(R Z4307 u90 90)⟩,⟨⟨(R u28 Z565 28),(R Z5365 u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7520 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2888,Z4811⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5466,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2189,Z3326,(R Z4918 u78 78)⟩,⟨⟨(R u7 Z1132 7),Z5765,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u46 Z2364 46) 62),Z3644,(R Z5027 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5049 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1276 121),Z5788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u79 Z2443 79),Z3780⟩,⟨⟨(R u1 Z389 1),(R (R Z5200 u86 86) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,Z6897,Z1729,Z1729⟩,Z2670,(R Z4754 u93 93)⟩,⟨⟨(R u46 Z656 46),(R Z5388 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,(R (R Z1976 u110 110) u118 118),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4863⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5504,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z2243,Z3471,(R (R Z4948 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5083 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1391 u92 92),Z5825,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2505 u128 128),Z3828⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5269 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1756,Z7077,Z1756,Z1756⟩,Z2757,(R Z4775 u86 86)⟩,⟨⟨Z758,(R Z5404 u90 90),Z758,Z758⟩,(R u100 Z2068 100),(R u121 Z3056 121),Z4882⟩,⟨⟨(R u28 Z988 28),Z5713,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2274,Z3531,(R (R Z4970 u78 78) u93 93)⟩⟩,⟨⟨⟨Z162,(R Z5113 u93 93),Z162,Z162⟩,⟨(R (R Z1469 u30 30) u61 61),Z5852,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2576,Z3880⟩,⟨⟨Z535,(R Z5323 u90 90),Z535,Z535⟩,⟨(R u100 Z1848 100),Z7303,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2852,(R Z4797 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5429 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u46 Z2141 46),Z3231,Z4901⟩,⟨⟨Z1049,Z5741,Z1049,Z1049⟩,Z2310,Z3589,(R Z5012 u78 78)⟩⟩,⟨⟨⟨Z268,Z5170,Z268,Z268⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6775,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2634,(R Z4736 u78 78)⟩,⟨⟨Z577,(R Z5370 u90 90),Z577,Z577⟩,⟨Z1897,Z7563,Z1897,Z1897⟩,(R (R Z2902 u54 54) u64 64),(R Z4819 u93 93)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5471,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,Z2198,Z3353,(R (R Z4926 u78 78) u86 86)⟩,⟨⟨(R u7 Z1141 7),Z5769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3651,(R Z5031 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5058 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,Z5798,Z1341,Z1341⟩,(R u46 Z2455 46),Z3789⟩,⟨⟨(R u65 Z418 65),(R (R Z5206 u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1740 100),Z6928,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2677,Z4760⟩,⟨⟨(R u46 Z670 46),(R Z5392 u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,(R u7 Z1990 7),(R u57 Z3021 57),Z4867⟩,⟨⟨(R u28 Z975 28),(R Z5535 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2249,Z3498,(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5087 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1397 28),Z5840,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u57 Z2512 57),Z3835⟩,⟨⟨Z493,(R Z5285 u86 86),Z493,Z493⟩,⟨Z1765,(R Z7093 u116 116),Z1765,Z1765⟩,(R (R Z2766 u118 118) u125 125),(R Z4783 u86 86)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5408 u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2083,(R u121 Z3060 121),Z4887⟩,⟨⟨Z999,Z5718,Z999,Z999⟩,(R u100 Z2279 100),Z3547,(R (R Z4975 u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5143,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1566,Z5860,Z1566,Z1566⟩,(R (R Z2586 u54 54) u58 58),Z3884⟩,⟨⟨Z551,(R (R Z5330 u90 90) u93 93),Z551,Z551⟩,⟨(R u100 Z1855 100),Z7349,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2872 u103 103),Z4803⟩,⟨⟨Z864,Z5458,Z864,Z864⟩,Z2164,Z3257,(R (R Z4905 u78 78) u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z5750,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R (R Z2345 u110 110) u125 125),Z3606,(R Z5016 u78 78)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5176,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655,(R Z4742 u78 78)⟩,⟨⟨Z594,(R Z5374 u90 90),Z594,Z594⟩,⟨(R (R Z1920 u69 69) u103 103),Z7663,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4851⟩,⟨⟨Z935,Z5482,Z935,Z935⟩,Z2214,Z3375,(R (R Z4931 u78 78) u86 86)⟩,⟨⟨(R u7 Z1148 7),Z5773,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2409,Z3691,(R Z5036 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5073 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z5810,Z1358,Z1358⟩,Z2463,Z3800⟩,⟨⟨Z440,(R Z5215 u86 86),Z440,Z440⟩,⟨Z1746,Z6978,Z1746,Z1746⟩,(R Z2689 u36 36),Z4764⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5396 u90 90),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R u7 Z1997 7),(R u57 Z3031 57),Z4873⟩,⟨⟨Z980,(R Z5551 u93 93),Z980,Z980⟩,Z2258,Z3505,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1404 28),Z5844,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨(R Z519 u15 15),(R (R Z5313 u90 90) u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1789 u36 36),Z7163,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2825,(R Z4789 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5412 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2115 121),(R u28 Z3091 28),Z4892⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5730,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2283 100),Z3563,(R Z5004 u78 78)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5152,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1579 u15 15),Z5868,(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R (R Z2610 u116 116) u122 122),(R Z4095 u78 78)⟩,⟨⟨Z555,(R (R Z5338 u90 90) u93 93),Z555,Z555⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7499 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R (R Z2877 u87 87) u103 103),Z4807⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,(R (R Z2185 u110 110) u122 122),(R (R Z3261 u125 125) u128 128),(R Z4913 u78 78)⟩,⟨⟨Z1088,Z5759,Z1088,Z1088⟩,(R u62 (R u46 Z2356 46) 62),Z3620,(R Z5020 u78 78)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5184,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,(R Z4746 u78 78)⟩,⟨⟨(R Z598 u92 92),(R Z5378 u90 90),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1925,Z7812,Z1925,Z1925⟩,(R u57 Z2946 57),Z4855⟩,⟨⟨Z942,Z5492,Z942,Z942⟩,Z2232,Z3388,(R (R (R Z4938 u78 78) u90 90) u93 93)⟩,⟨⟨Z1198,Z5780,Z1198,Z1198⟩,Z2428,Z3722,(R Z5040 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5045 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1231 u72 72) u86 86) u87 87),Z5785,(R (R (R Z1231 u72 72) u86 86) u87 87),(R (R (R Z1231 u72 72) u86 86) u87 87)⟩,(R u79 Z2437 79),Z3775⟩,⟨⟨(R u7 Z342 7),(R (R Z5193 u86 86) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),Z6894,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u116 116),(R Z4751 u86 86)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z5383 u90 90),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,(R Z1973 u118 118),(R u121 Z2961 121),Z4860⟩,⟨⟨Z958,Z5500,Z958,Z958⟩,Z2240,Z3430,(R (R Z4945 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5080 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u92 92),Z5821,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2501 u110 110) u128 128),Z3823⟩,⟨⟨Z470,(R Z5258 u86 86),Z470,Z470⟩,⟨(R u100 Z1753 100),Z7031,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2741 u54 54) u61 61),(R Z4769 u86 86)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5401 u90 90),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R Z2053 u36 36),(R u121 Z3047 121),Z4878⟩,⟨⟨(R u28 Z985 28),Z5710,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u100 Z2270 100),Z3522,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u28 Z1416 28) u32 32),Z5849,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,(R u121 Z2550 121),Z3866⟩,⟨⟨(R u79 Z526 79),(R Z5320 u90 90),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7172 u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2836,(R Z4794 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5417 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2126 121),(R (R (R Z3121 u92 92) u116 116) u122 122),Z4897⟩,⟨⟨Z1027,Z5737,Z1027,Z1027⟩,Z2291,Z3581,(R Z5009 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5164,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6727,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2620,(R Z4733 u78 78)⟩,⟨⟨(R u28 Z566 28),(R Z5366 u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7535,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2897,Z4812⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5467,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,Z2191,Z3335,(R Z4919 u78 78)⟩,⟨⟨(R u7 Z1135 7),Z5766,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u46 Z2365 46) 62),Z3645,(R Z5028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5052 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1277 121),Z5794,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u79 Z2446 79),Z3783⟩,⟨⟨(R u1 Z392 1),(R (R Z5201 u86 86) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1735 u36 36),Z6898,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2671,Z4757⟩,⟨⟨Z657,(R Z5389 u90 90),Z657,Z657⟩,(R u7 Z1984 7),Z3018,Z4864⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5506,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2245,Z3472,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5084 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1392 u92 92),Z5826,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2506 u110 110) u128 128),Z3829⟩,⟨⟨(R Z490 u90 90),(R Z5270 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1757,Z7078,Z1757,Z1757⟩,Z2758,(R Z4776 u86 86)⟩,⟨⟨(R Z780 u15 15),(R Z5405 u90 90),(R Z780 u15 15),(R Z780 u15 15)⟩,Z2070,(R u121 Z3057 121),Z4883⟩,⟨⟨Z989,Z5714,Z989,Z989⟩,Z2275,Z3534,(R (R Z4971 u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5138,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5854,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2581 u54 54) u58 58),Z3881⟩,⟨⟨(R u79 Z538 79),(R Z5324 u90 90),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u100 Z1849 100),Z7316,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2853,(R Z4798 u90 90)⟩,⟨⟨(R u65 Z854 65),Z5454,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u46 Z2149 46),(R (R Z3232 u61 61) u64 64),Z4902⟩,⟨⟨(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),Z5742,(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93),(R (R (R (R Z1070 u69 69) u86 86) u87 87) u93 93)⟩,Z2332,Z3591,(R Z5013 u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z5172,(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6852,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2635,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨Z581,(R Z5371 u90 90),Z581,Z581⟩,⟨Z1903,(R Z7566 u116 116),Z1903,Z1903⟩,(R (R Z2904 u54 54) u64 64),(R Z4824 u93 93)⟩,⟨⟨Z917,Z5473,Z917,Z917⟩,Z2207,Z3355,(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R u7 Z1143 7),Z5770,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2402,Z3663,(R Z5033 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5066 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1346 28),Z5799,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u46 Z2456 46),Z3793⟩,⟨⟨(R u65 Z421 65),(R (R Z5207 u86 86) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1741 100),Z6942,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2679,Z4761⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5393 u90 90),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R u7 Z1992 7),(R u57 Z3022 57),Z4868⟩,⟨⟨Z977,(R Z5544 u93 93),Z977,Z977⟩,Z2252,Z3500,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1398 28),Z5841,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u57 Z2518 57),Z3837⟩,⟨⟨(R Z514 u15 15),(R Z5296 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1779,Z7114,Z1779,Z1779⟩,(R (R Z2767 u118 118) u125 125),(R Z4784 u90 90)⟩,⟨⟨(R u96 Z803 96),(R Z5409 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u57 Z2089 57),Z3069,Z4888⟩,⟨⟨Z1002,Z5725,Z1002,Z1002⟩,Z2280,Z3548,(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨Z181,Z5145,Z181,Z181⟩,⟨Z1568,Z5862,Z1568,Z1568⟩,Z2596,Z3885⟩,⟨⟨(R u28 Z552 28),(R (R Z5333 u90 90) u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1857 100),Z7463,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2874 u87 87) u103 103),Z4804⟩,⟨⟨Z875,Z5459,Z875,Z875⟩,Z2166,(R (R Z3258 u125 125) u128 128),(R Z4906 u78 78)⟩,⟨⟨Z1077,Z5754,Z1077,Z1077⟩,(R (R Z2346 u110 110) u125 125),Z3609,(R Z5017 u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5178,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,(R Z4743 u78 78)⟩,⟨⟨(R Z595 u92 92),(R Z5375 u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7683 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R Z2928 u118 118) u128 128),Z4852⟩,⟨⟨Z938,Z5486,Z938,Z938⟩,Z2222,Z3382,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R u7 Z1149 7),Z5777,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2413,Z3696,(R Z5037 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5074 u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1379,Z5814,Z1379,Z1379⟩,(R u46 Z2465 46),Z3803⟩,⟨⟨Z452,(R Z5216 u86 86),Z452,Z452⟩,⟨(R u100 Z1749 100),(R Z6980 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2690 u36 36),Z4765⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5397 u90 90),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z2030,(R u57 Z3032 57),Z4874⟩,⟨⟨(R u28 Z981 28),(R Z5559 u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2261,Z3506,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5095,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1408 28),Z5845,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨(R u79 Z520 79),(R Z5316 u90 90),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1790 u36 36),Z7164,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2826,(R Z4790 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5413 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),(R (R Z3092 u58 58) u64 64),Z4893⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5732,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2284,Z3564,(R Z5005 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z5154,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5869,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,(R (R Z2611 u118 118) u122 122),(R Z4193 u86 86)⟩,⟨⟨(R u28 Z556 28),(R (R Z5339 u90 90) u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1866 100),Z7508,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2878,Z4808⟩,⟨⟨Z888,Z5463,Z888,Z888⟩,(R Z2186 u122 122),(R Z3263 u125 125),(R Z4914 u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5760,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u62 (R u46 Z2358 46) 62),Z3633,(R Z5021 u78 78)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5185,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),Z6889,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2660 u116 116),(R Z4747 u78 78)⟩,⟨⟨Z599,(R Z5379 u90 90),Z599,Z599⟩,⟨Z1931,Z7827,Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4856⟩,⟨⟨Z943,Z5493,Z943,Z943⟩,Z2236,Z3422,(R (R Z4941 u78 78) u90 90)⟩,⟨⟨(R Z1203 u32 32),Z5781,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2430,Z3732,(R Z5041 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5046 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1242 57),Z5786,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2439,Z3776⟩,⟨⟨(R u7 Z343 7),(R (R Z5197 u86 86) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2667,(R Z4752 u90 90)⟩,⟨⟨Z653,(R Z5384 u90 90),Z653,Z653⟩,(R (R Z1974 u110 110) u118 118),(R u121 Z2962 121),Z4861⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5501,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2241,Z3446,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5081 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1389 u92 92),Z5822,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2503 u110 110) u128 128),Z3826⟩,⟨⟨Z481,(R Z5261 u86 86),Z481,Z481⟩,⟨(R u100 Z1754 100),(R Z7032 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2743 u54 54) u61 61),(R Z4773 u86 86)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5402 u90 90),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R Z2055 u36 36),(R u121 Z3048 121),Z4880⟩,⟨⟨Z986,Z5711,Z986,Z986⟩,Z2272,Z3528,(R (R Z4968 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5101,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5850,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u121 Z2551 121),Z3868⟩,⟨⟨Z529,(R Z5321 u90 90),Z529,Z529⟩,⟨(R u100 Z1845 100),(R Z7200 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2848,(R Z4795 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5420 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2128 121),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z4898⟩,⟨⟨Z1032,Z5738,Z1032,Z1032⟩,Z2295,Z3585,(R Z5010 u78 78)⟩⟩,⟨⟨⟨Z247,Z5165,Z247,Z247⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6744,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2623,(R (R Z4734 u78 78) u86 86)⟩,⟨⟨Z573,(R Z5367 u90 90),Z573,Z573⟩,⟨Z1871,Z7561,Z1871,Z1871⟩,(R (R Z2899 u54 54) u64 64),(R Z4816 u93 93)⟩,⟨⟨(R Z914 u90 90),Z5468,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2194,Z3351,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z5767,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u46 Z2367 46) 62),Z3647,(R Z5029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5056 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1302 28),Z5796,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2448 u103 103),Z3784⟩,⟨⟨(R u1 Z398 1),(R (R Z5203 u86 86) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1736 u36 36),(R Z6899 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2673,Z4758⟩,⟨⟨(R u46 Z659 46),(R Z5390 u90 90),(R u46 Z659 46),(R u46 Z659 46)⟩,(R u7 Z1986 7),(R u57 Z3019 57),Z4865⟩,⟨⟨Z970,Z5507,Z970,Z970⟩,Z2246,Z3475,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5085 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z5827,Z1393,Z1393⟩,Z2507,Z3830⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5275 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1758,Z7079,Z1758,Z1758⟩,Z2761,(R Z4777 u86 86)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5406 u90 90),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u100 Z2073 100),(R u121 Z3058 121),Z4884⟩,⟨⟨(R u28 Z990 28),Z5715,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u100 Z2276 100),Z3545,(R (R Z4972 u78 78) u93 93)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5140,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5855,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2582 u54 54) u58 58),Z3882⟩,⟨⟨(R Z543 u67 67),(R Z5325 u90 90),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u100 Z1851 100),(R Z7318 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2856,(R Z4799 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5456,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2151,(R (R Z3233 u61 61) u64 64),Z4903⟩,⟨⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z5744,(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,(R (R Z2342 u110 110) u125 125),Z3594,(R Z5014 u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),Z5173,(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1659,Z6878,Z1659,Z1659⟩,Z2651,(R Z4740 u78 78)⟩,⟨⟨Z590,(R Z5372 u90 90),Z590,Z590⟩,⟨Z1905,Z7639,Z1905,Z1905⟩,Z2914,Z4849⟩,⟨⟨Z924,Z5479,Z924,Z924⟩,Z2210,Z3357,(R (R Z4929 u78 78) u86 86)⟩,⟨⟨(R u7 Z1145 7),Z5771,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2404,Z3689,(R Z5034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5067 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1347 28),Z5800,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2459,Z3795⟩,⟨⟨(R u65 Z422 65),(R Z5211 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1743,Z6955,Z1743,Z1743⟩,Z2681,Z4762⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5394 u90 90),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R u7 Z1995 7),(R u57 Z3029 57),Z4869⟩,⟨⟨(R u28 Z978 28),(R Z5547 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2254,Z3501,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1402 28),Z5842,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u121 Z2535 121),Z3839⟩,⟨⟨(R Z515 u15 15),(R Z5297 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1787 u36 36),Z7124,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4785 u90 90) u93 93)⟩,⟨⟨Z811,(R Z5410 u90 90),Z811,Z811⟩,(R u57 Z2095 57),Z3071,Z4889⟩,⟨⟨Z1008,Z5726,Z1008,Z1008⟩,Z2281,Z3550,(R Z5002 u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5146,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5864,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3886⟩,⟨⟨Z553,(R (R Z5335 u90 90) u93 93),Z553,Z553⟩,⟨(R u100 Z1859 100),Z7464,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2875 u87 87) u103 103),Z4805⟩,⟨⟨Z877,Z5460,Z877,Z877⟩,Z2171,(R (R Z3259 u125 125) u128 128),(R Z4910 u78 78)⟩,⟨⟨Z1079,Z5757,Z1079,Z1079⟩,(R u62 (R u46 Z2351 46) 62),Z3611,(R Z5018 u78 78)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5180,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2657,(R Z4744 u78 78)⟩,⟨⟨(R Z596 u92 92),(R Z5376 u90 90),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7684,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4853⟩,⟨⟨Z940,Z5488,Z940,Z940⟩,Z2224,Z3385,(R (R Z4936 u78 78) u86 86)⟩,⟨⟨Z1182,Z5778,Z1182,Z1182⟩,(R Z2423 u15 15),Z3716,(R Z5038 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5077 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1381,Z5817,Z1381,Z1381⟩,(R u46 Z2469 46),Z3805⟩,⟨⟨Z453,(R Z5218 u86 86),Z453,Z453⟩,⟨(R u100 Z1750 100),Z6988,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2691 u36 36),Z4766⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5398 u90 90),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z2044,(R u57 Z3033 57),Z4875⟩,⟨⟨Z982,(R Z5570 u93 93),Z982,Z982⟩,(R Z2264 u36 36),Z3517,(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1409 28),Z5846,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u121 Z2544 121),Z3860⟩,⟨⟨Z522,(R Z5317 u90 90),Z522,Z522⟩,⟨Z1791,Z7167,Z1791,Z1791⟩,Z2827,(R Z4791 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5414 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),(R (R (R Z3118 u116 116) u122 122) u128 128),Z4894⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5733,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u100 Z2285 100),Z3566,(R Z5006 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5155,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1586 96),Z5871,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4195 u86 86)⟩,⟨⟨(R u28 Z563 28),(R Z5363 u90 90),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7510 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2884,Z4809⟩,⟨⟨Z894,Z5464,Z894,Z894⟩,(R (R Z2187 u110 110) u122 122),Z3318,(R Z4915 u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5761,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u62 (R u46 Z2360 46) 62),Z3635,(R Z5022 u78 78)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5188,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1698 65),Z6890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u116 116),(R Z4748 u78 78)⟩,⟨⟨Z609,(R Z5380 u90 90),Z609,Z609⟩,⟨Z1937,Z7837,Z1937,Z1937⟩,(R u121 Z2955 121),Z4857⟩,⟨⟨Z945,Z5494,Z945,Z945⟩,Z2237,Z3425,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨Z1205,Z5782,Z1205,Z1205⟩,(R u79 Z2431 79),Z3754,(R Z5042 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20166 ok20166)
