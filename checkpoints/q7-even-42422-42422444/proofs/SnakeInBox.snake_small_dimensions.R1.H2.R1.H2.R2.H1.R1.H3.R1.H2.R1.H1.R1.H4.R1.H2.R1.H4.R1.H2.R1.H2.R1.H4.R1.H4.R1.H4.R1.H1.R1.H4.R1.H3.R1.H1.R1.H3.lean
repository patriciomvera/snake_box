import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 918836587021303866) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 1130514568553513002) (lf 114912455614601) (lf 114912455614601)) (lf 1630361895557480490)) (node (node (lf 112160656171140) (lf 123157785346106) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550856883) (lf 9150566957436944203852) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 6272586614173472079880) (lf 1712209) (lf 1712209)) (lf 2007269)) (node (node (lf 12550643867) (lf 8633895967397272535068) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276715) (lf 126452293828710) (lf 105015911276715) (lf 105015911276715)) (node (lf 136353804878024) (lf 7231799293808627335180) (lf 136353804878024) (lf 136353804878024)) (lf 3244301)) (node (node (lf 12013887651) (lf 918833287546896436) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1130511268676403222) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 8781532972581023940640) (lf 15772442819) (lf 15772442819)) (lf 3506491))) (node (node (node (lf 1335443) (lf 864791188308672523) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 8634112156672061128762) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829174317131) (lf 1130514569493037112) (lf 58829174317131) (lf 58829174317131)) (lf 1957999)) (node (node (lf 2214731785) (lf 125357748158536) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424645268) (lf 1035944470984310868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027423944) (lf 7231889363602151653384) (lf 14027423944) (lf 14027423944)) (lf 2039929)) (node (node (lf 103914386186389) (lf 6863008545114027376684) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244527) (lf 1130507969201946632) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853149) (lf 7674611223571009454092) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 12148056197) (lf 8043618185729653817398) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 1130514567479771162) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 7305793449980110340134) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 119857237147676) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 8634112159970596012096) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1130534361507938372) (lf 1679437) (lf 1679437)) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 117656200806486) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647172) (lf 8191237149027105013768) (lf 186922681647172) (lf 186922681647172)) (lf 8523604031)) (node (node (lf 1826977) (lf 900814491930394668) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 1130496974353940492) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756520526) (lf 7231952420594004721684) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3195173)) (node (node (lf 126456052375714) (lf 8043744286519220420662) (lf 126456052375714) (lf 126456052375714)) (node (lf 56630687883331) (lf 1103509462792863776) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 7674737348549831868472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 128654940913716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494649641645491191824) (lf 8634058121173113978952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898132676) (lf 5460866824533992112136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023669)) (node (node (lf 47832446984211) (lf 15435956326) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 1035951067114553440) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976631495) (lf 5682263784414951669772) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 12953329821) (lf 8634112148975479734316) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118368) (lf 1130500273425743892) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101305041) (lf 8191210135125922136086) (lf 15101305041) (lf 15101305041)) (lf 3260721)) (node (node (lf 15637717129) (lf 8043645209526441345082) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 1130500274633703462) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 8191291225207982391364) (lf 66528037642313) (lf 66528037642313)) (lf 3457381)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 90068884532267569981440010) (lf 954865383100809274) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399365) (lf 1130534359763107882) (lf 14027399365) (lf 14027399365)) (lf 9224444023324234498250)) (node (node (lf 139271) (lf 12483280954) (lf 139271) (lf 139271)) (node (lf 12550824083) (lf 1026932872743518284) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 7231862342004387381256) (lf 53331750395977) (lf 53331750395977)) (lf 8121147495)) (node (node (lf 14698373275) (lf 8043618171436002656284) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 1117021358905032810) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 29140078338083) (lf 1008905280094470196) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412161093) (lf 1130525562327777302) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 8191291207615796346916) (lf 57731139018789) (lf 57731139018789)) (lf 3309887))) (node (node (node (lf 1089541) (lf 918836583665713159) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 1053944575842664506) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829979607107) (lf 1130534360702631992) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929839)) (node (node (lf 5436088337) (lf 123158993305676) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 8412697199984778100822) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 8781415865796572561416) (lf 6107603027) (lf 6107603027)) (lf 2056427)) (node (node (lf 121506840682637) (lf 819749697698054188) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956079) (lf 1130517864806744072) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 8560226075896518934540) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 125906229436549) (lf 837769594705231926) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1130534358689366042) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 8191183124523274141738) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 10470015004) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 9150639008433912496192) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1130531063107223622) (lf 44535388872717) (lf 44535388872717)) (lf 1958122)) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1008926171754922074) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 7674737322161552801800) (lf 14295916693) (lf 14295916693)) (lf 1040481)) (node (node (lf 1564823) (lf 918828890439909420) (lf 1564823) (lf 1564823)) (node (lf 4362592305) (lf 1130511268005314572) (lf 4362592305) (lf 4362592305)) (node (lf 15101321435) (lf 8560117993903508357140) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 15637733541) (lf 8634058111277509328950) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 1130496975964553252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 8560226100085774745656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987))) (node (node (node (lf 13422895236) (lf 105565330604086) (lf 13422895236) (lf 13422895236)) (node (lf 12886352044) (lf 8486529204579442917448) (lf 12886352044) (lf 12886352044)) (node (lf 8707854107422429315212) (lf 6789068426640514777096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056439)) (node (node (lf 10256777044238822162438) (lf 15704506474) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 1117015860944175200) (lf 16711622839) (lf 16711622839)) (node (lf 14430150857) (lf 6272559594774731063308) (lf 14430150857) (lf 14430150857)) (lf 3293443)) (node (node (lf 123158188531868) (lf 9150638997438796218412) (lf 123158188531868) (lf 123158188531868)) (node (lf 1597507) (lf 1130514567077117972) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 7674737329858134196246) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391797)) (node (node (lf 15637880969) (lf 7527172404258653405242) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 8560226107782356140102) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 1053944578930204834) (lf 8265123232001670463546) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 1130512369932877872) (lf 128106595131529) (lf 128106595131529)) (lf 9224444022773874507946)) (node (node (lf 385031) (lf 125357211287616) (lf 385031) (lf 385031)) (node (lf 1387139475112869924) (lf 9150639015030982262860) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553310987325458780586000) (lf 6789149491433807593480) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679)) (node (node (lf 18143888236557) (lf 864776898818342940) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 1130485978969063432) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 10773348923200854310916) (lf 1053941276368257076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 1130493676758532122) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474425541) (lf 7231952430489609371686) (lf 128108474425541) (lf 128108474425541)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 1053947873035026443) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 8412616123096857378880) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233317385788735498) (lf 1130517868430622782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826572574799)) (node (node (lf 1812111379) (lf 125358553464916) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 981902374967394390) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 8560117987306438590472) (lf 14295916739) (lf 14295916739)) (lf 2056413)) (node (node (lf 8117288054694580748428) (lf 8043618180232095678508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732696719620923932726) (lf 1130534357481406472) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1826911) (lf 6789122476433113088020) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 10846928735012479320070) (lf 8265006136212335362102) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 1130500274231050272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 8781695107665167712298) (lf 135805324288199) (lf 135805324288199)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 128654404042796) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1116998269160849472) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1130531063375659082) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 117110136348821) (lf 125359358771296) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 8634112174264247173210) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 7674755336560062316552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 991297)) (node (node (lf 1318945) (lf 8043744281021662281772) (lf 1318945) (lf 1318945)) (node (lf 11806208975238511067168) (lf 1130525561656688652) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1843297) (lf 8560181044298291658772) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 12416508041) (lf 8634103147273783115830) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 1130511269615927332) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 7305793463174249873470) (lf 66527500755045) (lf 66527500755045)) (lf 3244383))) (node (node (node (lf 614411) (lf 126456051843126) (lf 614411) (lf 614411)) (node (lf 3557187619) (lf 1035937872975020104) (lf 3557187619) (lf 3557187619)) (node (lf 6376005711) (lf 6272568599774962565128) (lf 6376005711) (lf 6376005711)) (lf 2056419)) (node (node (lf 32437539397651) (lf 7084324429206577840156) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 16711868617) (lf 7231790286609372577804) (lf 16711868617) (lf 16711868617)) (lf 3178761)) (node (node (lf 2886000675) (lf 1116987274044571692) (lf 2886000675) (lf 2886000675)) (node (lf 5570650179) (lf 1130488178931875862) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 8560009910810986151962) (lf 6913024035) (lf 6913024035)) (lf 3424567)) (node (node (lf 1044936279761125512) (lf 9150485882748046737466) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1130525563401519142) (lf 57729796874249) (lf 57729796874249)) (lf 15638257865) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 9150566947541339553850) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012041) (lf 1130531061630828592) (lf 15638012041) (lf 15638012041)) (lf 15906676941)) (node (node (lf 1140957193) (lf 112163608428616) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 8412724220483030745172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 7674593206973476683784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712130743)) (node (node (lf 1279038238836817932) (lf 8486484144393913319452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1130494775062216712) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 6789149493632830849036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162391)) (node (node (lf 15369281699) (lf 7084387493895012302902) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115943860034904068) (lf 1130504671874973722) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003056068993060733092) (lf 8191183122324250886182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 126451354222603) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 981890280339488832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860459299010) (lf 1130514570298343492) (lf 119860459299010) (lf 119860459299010)) (lf 69826438324271)) (node (node (lf 12013707411) (lf 14228111444) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1026938371241181270) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 8560145008904202862600) (lf 14430134419) (lf 14430134419)) (lf 1810621)) (node (node (lf 8117414157133615890572) (lf 8486367059599694495788) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405495) (lf 1130488178260787212) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 6789149498030877360148) (lf 52232909938767) (lf 52232909938767)) (lf 3244321)) (node (node (lf 88859811120685952352403462) (lf 864791192469504054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1130512368859136032) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 7305793459875714990136) (lf 135805726941383) (lf 135805726941383)) (lf 3342673))) (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 954873079682203720) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (lf 811091)) (node (node (lf 954862087519248530) (lf 128658162139236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1405158271937331252) (lf 9150639022727563657306) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14967038151) (lf 8781587002582412951560) (lf 14967038151) (lf 14967038151)) (lf 3162371)) (node (node (lf 1297089473536073756) (lf 8486511174787770613804) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 106115691323553) (lf 1130491477332590612) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 6789149499130388987926) (lf 123710025212113) (lf 123710025212113)) (lf 3457325)) (node (node (lf 11879620745) (lf 1053942375879884854) (lf 11879620745) (lf 11879620745)) (node (lf 126458200129735) (lf 1130525563267301412) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500755017) (lf 8560181067388035842110) (lf 66527500755017) (lf 66527500755017)) (lf 3514795))) (node (node (node (lf 81000833945388945089052676) (lf 12214845494) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 1117002666804641864) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 10404224881745549475850) (lf 6863008536317934354460) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1414164371814629418) (lf 1117018060370149476) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950537) (lf 8191020978444014092300) (lf 16711950537) (lf 16711950537)) (lf 3293449)) (node (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8560289133987883630618) (lf 15369789603) (lf 15369789603)) (lf 3309881)) (node (node (lf 32438747504683) (lf 8486421110491804434490) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 1130504672948715562) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425608) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 7896161328929044070458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012103) (lf 1130517867088445482) (lf 15638012103) (lf 15638012103)) (lf 131407546245323)) (node (node (lf 112161729912964) (lf 125356808634426) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388643) (lf 981896877409255500) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412361) (lf 8559982879317617229832) (lf 53331750412361) (lf 53331750412361)) (lf 2007253)) (node (node (lf 14698127515) (lf 819740901605031964) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 1117019159881777254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354475983048) (lf 7453160222693544607756) (lf 136354475983048) (lf 136354475983048)) (lf 3260685)) (node (node (lf 15235113123) (lf 918833288486420532) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 1130512368188047382) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 8191291205416773091360) (lf 15772442787) (lf 15772442787)) (lf 3162431))) (node (node (node (lf 1597587) (lf 100064014286859) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1035930176393625658) (lf 97318390292645) (lf 97318390292645)) (node (lf 50032947060803) (lf 1130517868027969592) (lf 50032947060803) (lf 50032947060803)) (lf 62129856929895)) (node (node (lf 3288473609) (lf 13422690376) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1117009263874408532) (lf 1499191) (lf 1499191)) (node (lf 15034097868) (lf 7305676339897124077576) (lf 15034097868) (lf 15034097868)) (lf 16712130793)) (node (node (lf 103914386186381) (lf 7084369473998944649260) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956091) (lf 1130511267736879112) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 7674728317161321299980) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 15369412773) (lf 8486340043499488362550) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 1130517866014703642) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7674728331454972461094) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1035933474928508992) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1130514570432561222) (lf 44535388921925) (lf 44535388921925)) (lf 16040935654)) (node (node (lf 46732801187861) (lf 136353804124246) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8412724223781565628506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647124) (lf 8560172030501967134728) (lf 186922681647124) (lf 186922681647124)) (lf 69826438225983)) (node (node (lf 1269911) (lf 8043699245025388494892) (lf 1269911) (lf 1269911)) (node (lf 35738356228145) (lf 1130500272888872972) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913288357932669026382) (lf 7305739396888977145876) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3309861)) (node (node (lf 11879637157) (lf 8265123229802647207990) (lf 11879637157) (lf 11879637157)) (node (lf 56630687948871) (lf 1130531060557086752) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8781541992974418231352) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 1188989884648439812) (lf 12080513076) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678096) (lf 981894678385999944) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8117504253868195217548) (lf 5534653800828964536328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056437)) (node (node (lf 1252030384766599174) (lf 15436071014) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12416639157) (lf 1035951068054077536) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 5903624713299868942348) (lf 135804653068487) (lf 135804653068487)) (lf 3252619)) (node (node (lf 15100813469) (lf 1035922479812231212) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305052832) (lf 1130507970007253012) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101304993) (lf 7305793441184017317910) (lf 15101304993) (lf 15101304993)) (lf 3309873)) (node (node (lf 12416589961) (lf 8633941019886220738618) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 1103483074916057126) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 8560226106682844512324) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506533)))) (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 102266125508770) (lf 954865384040333370) (lf 102266125508770) (lf 102266125508770)) (node (lf 128107132035269) (lf 1130504673351368752) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234498218)) (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (node (lf 6863008549520194945170) (lf 9150611993433217990732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 7305649318299359805448) (lf 62127843418185) (lf 62127843418185)) (lf 8121147447)) (node (node (lf 981886983818403986) (lf 8633913981795782049820) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107381) (lf 136347898544240) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275530) (lf 6051252709085342334988) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535)) (node (node (lf 55528894275619) (lf 1008905281033994292) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 1130531059885998102) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339076) (lf 6789167522324991524902) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935))) (node (node (node (lf 872488965) (lf 981886979388424199) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1116994970223247418) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 1130511271360757822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826572574823)) (node (node (lf 5436219409) (lf 13691125836) (lf 5436219409) (lf 5436219409)) (node (lf 65424767508503) (lf 8486484176279750525014) (lf 65424767508503) (lf 65424767508503)) (node (lf 6107619411) (lf 7231952413996934955016) (lf 6107619411) (lf 6107619411)) (lf 2056411)) (node (node (lf 103914386137229) (lf 819749698637578284) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576148527) (lf 1130525561388253192) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 8560289126291302236172) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 8412526040113556504708) (lf 7379562420672666271798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1130493677161185312) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 8560118005998136262698) (lf 128108608643271) (lf 128108608643271)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1053947874377547840) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 1130534361642156102) (lf 114912724082885) (lf 114912724082885)) (lf 1958118)) (node (node (lf 117108525670547) (lf 14630649946) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 8634103167064992415834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803989) (lf 8191246156226359771144) (lf 14832803989) (lf 14832803989)) (lf 1040449)) (node (node (lf 1826967) (lf 8265096202707324796972) (lf 1826967) (lf 1826967)) (node (lf 4362592289) (lf 1130512367516958732) (lf 4362592289) (lf 4362592289)) (node (lf 15101321431) (lf 8560145015501272629268) (lf 15101321431) (lf 15101321431)) (lf 3260711)) (node (node (lf 12416589991) (lf 981884781841825846) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 1130500274499485732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 8560289150480558047288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139))) (node (node (node (lf 106507) (lf 109963377180726) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1026930673720262728) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 8559955857719852957704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023651)) (node (node (lf 14429905047) (lf 16643981424) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 123153758945376) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 6493920523659648335884) (lf 16711868629) (lf 16711868629)) (lf 3318163)) (node (node (lf 1335331) (lf 1053936879261270060) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1130517865612050452) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7674755344256643710998) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 828759099600830600) (lf 7822320309438543102010) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 1130512369261789222) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 8560289160376162697290) (lf 136904835916005) (lf 136904835916005)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 128655344099490) (lf 8486484160886587736122) (lf 128655344099490) (lf 128655344099490)) (node (lf 15638077641) (lf 1130514568956166192) (lf 15638077641) (lf 15638077641)) (lf 15906726117)) (node (node (lf 647175) (lf 126456722931776) (lf 647175) (lf 647175)) (node (lf 1387137825643986964) (lf 1117004865827897420) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 7231871349203642138632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 8412616103305648078876) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 1130488177992351752) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 7674566187574735667212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 10773348927598900822020) (lf 9150639001836842729524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 1130494776270176282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 7305739406784581795878) (lf 125909316706469) (lf 125909316706469)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 105560632983559) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 8486403099391829803072) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410282221763) (lf 1130525565012131902) (lf 120410282221763) (lf 120410282221763)) (lf 69826438324327)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 8412724221582542372950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 8781478916191355863048) (lf 14295916691) (lf 14295916691)) (lf 2056381)) (node (node (lf 8117414157133615939732) (lf 8633913990591875072044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732696719620923932718) (lf 1103463281961631756) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 53332690034775) (lf 7453205263087864905748) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 10847144907794593103878) (lf 8412580088802280210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1130504672277626912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 7674728336952530599984) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 73735) (lf 11543642156) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 8265060189303468556360) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 1130534361910591562) (lf 121509793849485) (lf 121509793849485)) (lf 7584210993)) (node (node (lf 117110136283269) (lf 15033303136) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 1035947768579670106) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 8560199052099731406856) (lf 1761367) (lf 1761367)) (lf 925793)) (node (node (lf 53330676293661) (lf 8265105209906579554348) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 1130534357749841932) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 7674755343157132083220) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 15637880999) (lf 8634112154473037873206) (lf 15637880999) (lf 15637880999)) (node (lf 117661167575234) (lf 1130512369127571492) (lf 117661167575234) (lf 117661167575234)) (node (lf 57731273498697) (lf 7674728344649111994430) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 1155085) (lf 128655075131446) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 9150620998433449492552) (lf 3959873587) (lf 3959873587)) (node (lf 7449747535) (lf 7231799291609604079624) (lf 7449747535) (lf 7449747535)) (lf 2056403)) (node (node (lf 50029725442067) (lf 7895981168451274506268) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116998273120780468) (lf 1053967665586847844) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101239497) (lf 7305577262904345001996) (lf 15101239497) (lf 15101239497)) (lf 3211529)) (node (node (lf 11208532131) (lf 7084369478396991160372) (lf 11208532131) (lf 11208532131)) (node (lf 6644392003) (lf 1130491477466808342) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 6789149501329412243482) (lf 15504023779) (lf 15504023779)) (lf 3178809)) (node (node (lf 1044936280432230536) (lf 900822188511789114) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532530700077006856) (lf 1130531060959739942) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16712016101) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 837764092583575559) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 981886981804605498) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1130534360165761072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676909)) (node (node (lf 2214731789) (lf 116561655005256) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 1008922872280514644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8191102041038283653128) (lf 123709085556937) (lf 123709085556937)) (lf 16577781975)) (node (node (lf 88521223397525) (lf 981870489130188828) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 1130496974085505032) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 7231871351402665394188) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 125906229436579) (lf 7379535399074901999670) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342723) (lf 1130507970409906202) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 8560118003799113007142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 1008911877164236864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128656552321218) (lf 1130517868833275972) (lf 128656552321218) (lf 128656552321218)) (lf 69826438291535)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 8634112172065223917654) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (lf 1126034063100707004)) (node (node (lf 1319067) (lf 8633941012189639344172) (lf 1319067) (lf 1319067)) (node (lf 12953575611) (lf 1130491476795719692) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451415) (lf 7231889370199221420052) (lf 69825364451415) (lf 69825364451415)) (lf 3277089)) (node (node (lf 12282290339) (lf 8043699250522946633782) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 1130514567882424352) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 7674728341350577111096) (lf 135805726941351) (lf 135805726941351)) (lf 3375445))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 8265105225299742343240) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 1130531064717836382) (lf 121510062301325) (lf 121510062301325)) (lf 811059)) (node (node (lf 954862087049461892) (lf 15301738596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308769138242404404) (lf 1053962168028708954) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14967038103) (lf 8560289124092278980616) (lf 14967038103) (lf 14967038103)) (lf 3187075)) (node (node (lf 10625756967207516209168) (lf 8634085127377715462188) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115557105825) (lf 1130493676355878932) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321425) (lf 8191102048734865047574) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 15637815461) (lf 9150639002936354357302) (lf 15637815461) (lf 15637815461)) (node (lf 126458200121538) (lf 1130531060825522212) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642341) (lf 8560226103384309628990) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))) (node (node (node (lf 81000834017446539126980612) (lf 105565599039546) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 109959619412040) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 8559964864919107715080) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 10404368996933625331722) (lf 7084369465202851627036) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414164371814629402) (lf 1053968764158951526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867253227720) (lf 8559955859918876213260) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3326217)) (node (node (lf 11476983971) (lf 8633941016587685855284) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 6789149504627947126816) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 58827026571307) (lf 8633995063081749282874) (lf 58827026571307) (lf 58827026571307)) (node (lf 110514274869385) (lf 1130507971483648042) (lf 110514274869385) (lf 110514274869385)) (lf 1925227) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 1130525563669954602) (lf 13490512009) (lf 13490512009)) (lf 131407411765419)) (node (node (lf 112161730035853) (lf 128655343566906) (lf 112161730035853) (lf 112161730035853)) (node (lf 12282388627) (lf 9150593979034708475980) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 6125039683181291503624) (lf 62127843434569) (lf 62127843434569)) (lf 2007221)) (node (node (lf 102814874558611) (lf 819740902544556060) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 1117021358502314090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354475966664) (lf 7674521151578461880332) (lf 136354475966664) (lf 136354475966664)) (lf 3293453)) (node (node (lf 8338730055520019054755) (lf 954862084565925940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1130514567211335702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 6789149506826970382372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351))) (node (node (node (lf 1597603) (lf 864793387331960839) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 1035930177333149754) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 1130525564609478712) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574827)) (node (node (lf 5435957257) (lf 13422805064) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930791) (lf 116556689178708) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034097864) (lf 7674611221371986198536) (lf 15034097864) (lf 15034097864)) (lf 16712016057)) (node (node (lf 88521223348365) (lf 8043600165833586163756) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211759) (lf 1130512367248523272) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 8560172032700990390284) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 15369281669) (lf 8633913996089433210934) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853765) (lf 1130525562596212762) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 7674737338654227218470) (lf 57731273252903) (lf 57731273252903)) (lf 3408201))) (node (node (node (lf 13221568645) (lf 10469900316) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 1035933475868033088) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1130517868967493702) (lf 44535388921869) (lf 44535388921869)) (lf 16040935654)) (node (node (lf 10182836931262867980292) (lf 14362329174) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8486511200076538052698) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 8781532959386884407304) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1040505)) (node (node (lf 1564827) (lf 918828889500385324) (lf 1564827) (lf 1564827)) (node (lf 35738356228129) (lf 1130504670935449612) (lf 35738356228129) (lf 35738356228129)) (node (lf 12913288357382577635406) (lf 7674674278363839266836) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3162407)) (node (node (lf 12416508069) (lf 8412697182392592056374) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 1130534359092019232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 8191264197013148352568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285))) (node (node (node (lf 1188989885118226438) (lf 12080627764) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11216124835161333661712) (lf 1008916275210747976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8707800064226900869260) (lf 5682227753418909384712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007267)) (node (node (lf 1252047976952643590) (lf 15704391786) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953526455) (lf 1053965465624068192) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 15101075617) (lf 1035922480751755308) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 1130511268542185492) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709890896033) (lf 7453367393773962166294) (lf 123709890896033) (lf 123709890896033)) (lf 3326257)) (node (node (lf 15637881009) (lf 864793390553235514) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 1130504672680280102) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 8781587035567761784900) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 128654404575394) (lf 8043744288718243676218) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455598217) (lf 1130507971886301232) (lf 114912455598217) (lf 114912455598217)) (lf 9224444023324234301610)) (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 1035940071998275660) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 7674584199774221926408) (lf 62128917192781) (lf 62128917192781)) (lf 8523800679)) (node (node (lf 1286173) (lf 837755301054070812) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 1130480481410842632) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275482) (lf 6125039685380314759180) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303)) (node (node (lf 29140078338053) (lf 8634103146174271488052) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042054213) (lf 1130534358420930582) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339044) (lf 6789194543922755797030) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 1053944574500093959) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 102263038017594) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291179273090748661770) (lf 1130512370872401982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856897103)) (node (node (lf 1204243) (lf 136353133035596) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 8634058128869695373398) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 7305739390291907379208) (lf 14430150867) (lf 14430150867)) (lf 2056379)) (node (node (lf 121506572181645) (lf 7084387488397454164012) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705591) (lf 1103509461182251016) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 6125012668180596998164) (lf 14832738461) (lf 14832738461)) (lf 3293467)) (node (node (lf 1368103) (lf 7527136373262611120182) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1130494776672829472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777095) (lf 7674728333653995716650) (lf 131407277777095) (lf 131407277777095)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1116998268758130752) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 1130517869235929162) (lf 130306155323595) (lf 130306155323595)) (lf 16040935654)) (node (node (lf 117110136283283) (lf 136354072559706) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 9150612001129799385178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295802005) (lf 8560181037701221892104) (lf 14295802005) (lf 14295802005)) (lf 991345)) (node (node (lf 1827007) (lf 954857686519414828) (lf 1827007) (lf 1827007)) (node (lf 35737953509409) (lf 1130514566540247052) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070935) (lf 7674728321559367811092) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 11879637129) (lf 981884782781349942) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 1130504672546062372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8781650079365475319864) (lf 1908841) (lf 1908841)) (lf 3162463))) (node (node (node (lf 221195) (lf 116560447045686) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 9150611991234194735176) (lf 3691421747) (lf 3691421747)) (node (lf 5436465227) (lf 5903633718300100444168) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 117659959222418) (lf 1032304) (lf 117659959222418) (lf 117659959222418)) (node (lf 136902151184565) (lf 1117015861346893920) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101255881) (lf 6789068428839538032652) (lf 15101255881) (lf 15101255881)) (lf 3326211)) (node (node (lf 2617548835) (lf 1116987273641852972) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 1130525562193559572) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 8560289131788860375062) (lf 7181475939) (lf 7181475939)) (lf 3506485)) (node (node (lf 1044936280432230564) (lf 8265042167208377647162) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 1130514568285077542) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 8781695136252470034526) (lf 136904835915977) (lf 136904835915977)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 12885426183) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 8634058113476532584506) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 1130517867491098672) (lf 14027399305) (lf 14027399305)) (lf 15906726093)) (node (node (lf 647215) (lf 12885819456) (lf 647215) (lf 647215)) (node (lf 99517816152213) (lf 112158642667596) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487312) (lf 7305658325498614562824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130791)) (node (node (lf 18143888187405) (lf 900805695837372444) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1130491476527284232) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675162) (lf 8191075021639542636556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 11611185315) (lf 1053941277307781172) (lf 11611185315) (lf 11611185315)) (node (lf 97926681079912863791333380) (lf 1130496975293464602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 7453313359374526644262) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 105561572507659) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 8634058116775067467840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206375243971) (lf 1130531062570352702) (lf 129206375243971) (lf 129206375243971)) (lf 61030076833871)) (node (node (lf 10134659219) (lf 14227996756) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8486511197877514797142) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 7305766411889671651336) (lf 14698602707) (lf 14698602707)) (lf 1941725)) (node (node (lf 8117414157133615939724) (lf 7379562415175108132908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719620923899950) (lf 1130484879725854732) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825498701915) (lf 6789140490831622602772) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 10847144912192639614982) (lf 8633941017687197483062) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1130507970812559392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 8191291214212866113584) (lf 131407143526599) (lf 131407143526599)) (lf 3244369))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 918844282663174216) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 1130525566220091472) (lf 130305886871693) (lf 130305886871693)) (lf 62129856716849)) (node (node (lf 810733704834072708) (lf 15033417824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 1035947769519194202) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232641372183) (lf 8191291192222633558024) (lf 52232641372183) (lf 52232641372183)) (lf 925761)) (node (node (lf 1297071879269613584) (lf 963864886713696300) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 106115691389105) (lf 1130485979774369812) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 8560226080294565445652) (lf 6510338081) (lf 6510338081)) (lf 3244331)) (node (node (lf 15637733513) (lf 1035927977370370102) (lf 15637733513) (lf 15637733513)) (node (lf 126457260597442) (lf 1130514568150859812) (lf 126457260597442) (lf 126457260597442)) (node (lf 66528037642343) (lf 8560172060188781084734) (lf 66528037642343) (lf 66528037642343)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 12214730806) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405347) (lf 1035937873914544200) (lf 3691405347) (lf 3691405347)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (lf 2056371)) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1117018059967430756) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 7453151215494289850380) (lf 16711950549) (lf 16711950549)) (lf 3227913)) (node (node (lf 11476967587) (lf 8633895980591412068404) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 8560172040397571784730) (lf 15772459235) (lf 15772459235)) (lf 3227961)) (node (node (lf 1044936280432214152) (lf 7896125300132025040954) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912455614661) (lf 1130534359494672422) (lf 114912455614661) (lf 114912455614661)) (lf 15638241481) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 864785690750451719) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1008908579568877626) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130507972423172152) (lf 1663051) (lf 1663051)) (lf 15906480301)) (node (node (lf 3288473613) (lf 119860189937736) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 1008922873220038740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 8560036922513145774088) (lf 123159329734856) (lf 123159329734856)) (lf 16577650871)) (node (node (lf 88521223397517) (lf 1035913683719208988) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 7674593209172499939340) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 12148121765) (lf 7527109351664846848054) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853827) (lf 1130511268944838682) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074085041038983332) (lf 8781478932684030279718) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1008911878103760960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128657491853515) (lf 1130525565414785092) (lf 128657491853515) (lf 128657491853515)) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1035945570495938646) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 7453367386077380771848) (lf 1744981) (lf 1744981)) (lf 8523735135)) (node (node (lf 1319063) (lf 864785694911365164) (lf 1319063) (lf 1319063)) (node (lf 12953575607) (lf 1130493675819008012) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451407) (lf 6789194534027151147028) (lf 69825364451407) (lf 69825364451407)) (lf 3293473)) (node (node (lf 15503515811) (lf 8486421108292781178934) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 1130517866417356832) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 8560172056890246201400) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 1188959098322862084) (lf 119858847760436) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11215908654132681342992) (lf 963880278936961096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323533) (lf 1130534363252768862) (lf 130306155323533) (lf 130306155323533)) (lf 679987)) (node (node (lf 954862087519248516) (lf 136354743648356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058732695606) (lf 119855224062042) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16577650887) (lf 8781695088973470040072) (lf 16577650887) (lf 16577650887)) (lf 3195139)) (node (node (lf 1297089473536073744) (lf 8634103141776224976940) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 106115288670369) (lf 1130494775867523092) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321377) (lf 8191183113528157863958) (lf 15101321377) (lf 15101321377)) (lf 3211569)) (node (node (lf 12416491657) (lf 1053942376819408950) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7674737355146901635140) (lf 62129454227529) (lf 62129454227529)) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 116560715481146) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 1117002667207360584) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (lf 9224480056518695862450)) (node (node (lf 10404369013426366930954) (lf 8043600157037493141532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1414164371814563866) (lf 1053968765098475622) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123159665344712) (lf 8781316788803793485836) (lf 123159665344712) (lf 123159665344712)) (lf 3178765)) (node (node (lf 12013854883) (lf 900818889037381684) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1130504671606538262) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 7674728328156437577760) (lf 15504007363) (lf 15504007363)) (lf 3440955)) (node (node (lf 58827831877675) (lf 918836586081779770) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399367) (lf 1130511270018580522) (lf 14027399367) (lf 14027399367)) (lf 61030076604459) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 8486457139288823463994) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128106595147913) (lf 1130531061228175402) (lf 128106595147913) (lf 128106595147913)) (lf 129207851638955)) (node (node (lf 139275) (lf 136351925076026) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 8560009900915381501960) (lf 62128917192783) (lf 62128917192783)) (lf 8523817079)) (node (node (lf 120409073885339) (lf 7527109337371195686940) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224218816401005428890) (lf 128651317084266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 8559964867118130970636) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 1351717) (lf 954862085505450036) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1130517865746268182) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069)) (lf 3277119))) (node (node (node (lf 106663500726404) (lf 864793387331960843) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 1053944574903140410) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979639883) (lf 1130531062167699512) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929871)) (node (node (lf 3288604689) (lf 116561923440716) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 1117009264277127252) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 8560054936911655288840) (lf 5839167571) (lf 5839167571)) (lf 1121531563521933496)) (node (node (lf 103914654638221) (lf 8633895976193365557292) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956087) (lf 1130514566271811592) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304989) (lf 7674737324360576057356) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 125906229502117) (lf 837769593765707830) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1130531060154433562) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 8560289140584953397286) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 1053947873438023744) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1130525565549002822) (lf 42336231399437) (lf 42336231399437)) (lf 16040935654)) (node (node (lf 10182981046450943836164) (lf 123159932829786) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1008926170815397978) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922681532436) (lf 7453376393276635529224) (lf 186922681532436) (lf 186922681532436)) (lf 1040497)) (node (node (lf 1826971) (lf 9150503889449974857772) (lf 1826971) (lf 1826971)) (node (lf 35738356162593) (lf 1130507969470382092) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195735) (lf 8191183112428646236180) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 11208532105) (lf 8486484158687564480566) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1130494776941264932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 8560199078488010473528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067))) (node (node (node (lf 13490004101) (lf 102266795671606) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 9150593976835685220424) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132620) (lf 6124949611188743929864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007219)) (node (node (lf 1252047979033059334) (lf 136355146301546) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 136902151184567) (lf 1053965466563592288) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101255893) (lf 6124985642184786214924) (lf 15101255893) (lf 15101255893)) (lf 3285391)) (node (node (lf 123708011454621) (lf 1053936878321745964) (lf 123708011454621) (lf 123708011454621)) (node (lf 869298094524989600) (lf 1130512368053829652) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15101206689) (lf 7674728322658879438870) (lf 15101206689) (lf 15101206689)) (lf 3375413)) (node (node (lf 15637815433) (lf 864793391492759610) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453641) (lf 1130507971215212582) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 8781650085962545086532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 128655344107691) (lf 963872583295090746) (lf 128655344107691) (lf 128655344107691)) (node (lf 13490495625) (lf 1130511270421233712) (lf 13490495625) (lf 13490495625)) (lf 9224435015574619766954)) (node (node (lf 385035) (lf 117660629778496) (lf 385035) (lf 385035)) (node (lf 31339638464533) (lf 9150621000632472748108) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 6272640657369000624136) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631)) (node (node (lf 18143888236565) (lf 8043645193033766928412) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 1130484879457419272) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 55528894341157) (lf 8634112153373526245428) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1130491477735243802) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 7010591501604692099110) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 1053947873035026439) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 1116994970625966138) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291233317385855918090) (lf 1130514569895690302) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856897071)) (node (node (lf 1543675923) (lf 13691240524) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 981902374027870294) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 7674674271766769500168) (lf 14698586323) (lf 14698586323)) (lf 2056429)) (node (node (lf 6936696433977169445004) (lf 7527109346167288709164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893935570990) (lf 1130531058946473992) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 8265136760400524181660) (lf 6125039689778361270292) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326235)) (node (node (lf 56628540203047) (lf 8043645207327418089526) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 1130496975696117792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 8560289142783976652842) (lf 131407277777063) (lf 131407277777063)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 105561572900928) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1130525565817438282) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913489)) (node (node (lf 99516339626117) (lf 14630764634) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1026940570264436826) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 8781541966586139164680) (lf 121510330671253) (lf 121510330671253)) (lf 991329)) (node (node (lf 999903581619568790) (lf 954857687458938924) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4362477601) (lf 1130517865075179532) (lf 4362477601) (lf 4362477601)) (node (lf 123160269373654) (lf 8781532965983954173972) (lf 123160269373654) (lf 123160269373654)) (lf 3326247)) (node (node (lf 15637815463) (lf 8634085132875273601078) (lf 15637815463) (lf 15637815463)) (node (lf 127007083520195) (lf 1130507971080994852) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 8781695115361749106744) (lf 62129454243941) (lf 62129454243941)) (lf 3211615))) (node (node (node (lf 352267) (lf 117659958689846) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 8634112164368642523208) (lf 3959857203) (lf 3959857203)) (node (lf 5436465223) (lf 6124994647185017716744) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 1269787) (lf 16644030584) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1035953266137808996) (lf 16711622837) (lf 16711622837)) (node (lf 16711950551) (lf 7010429357724455305228) (lf 16711950551) (lf 16711950551)) (lf 3514795)) (node (node (lf 2885984291) (lf 94566456623148) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1130534358286712852) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 6125039693076896153626) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 1044931881714614408) (lf 900822187572265018) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 1130517866820010022) (lf 57729259970569) (lf 57729259970569)) (lf 16712016103) (lf 3342697)))) (node (node (node (node (lf 548899) (lf 12885426187) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 981886980865081402) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 1130525564072607792) (lf 128107132035209) (lf 128107132035209)) (lf 15906726061)) (node (node (lf 9961593105863934033926) (lf 12885934144) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973625493) (lf 1117004866230616140) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298454544) (lf 7453232278088559411208) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130775)) (node (node (lf 1279039888305635348) (lf 9150503880653881835548) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 8560009903114404757516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227925)) (node (node (lf 12148056227) (lf 98964503134260) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115941660810297348) (lf 1130500273828397082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 7674674288259443916838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 1008923970718318603) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 981890279399964736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314768067) (lf 1130534361105285182) (lf 129207314768067) (lf 129207314768067)) (lf 69826438324303)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1008923971792142422) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 7674701293364533772296) (lf 14430134467) (lf 14430134467)) (lf 1941693)) (node (node (lf 8117414155484147122316) (lf 8043645201829859950636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070832541742) (lf 1130485979237498892) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701911) (lf 7231862348601457147924) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 10847144912193109417990) (lf 9150449851752004452406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 1130511269347491872) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 8191210153817619808312) (lf 127008828350631) (lf 127008828350631)) (lf 3260753))) (node (node (node (lf 319495) (lf 11543756844) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 9150503904843137646664) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323589) (lf 1130531063778312272) (lf 130306155323589) (lf 130306155323589)) (lf 62129454063665)) (node (node (lf 954848892909928580) (lf 126459138850916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 1053962167089184858) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134471) (lf 8560226073697495678984) (lf 14430134471) (lf 14430134471)) (lf 794689)) (node (node (lf 1297089471455658000) (lf 8634058105779951190060) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 106115691389089) (lf 1130488178797658132) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 6272586621870053474326) (lf 6510223393) (lf 6510223393)) (lf 3309867)) (node (node (lf 12416589989) (lf 1035927978309894198) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575462789314) (lf 1130517866685792292) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454243913) (lf 7674737351848366751806) (lf 62129454243913) (lf 62129454243913)) (lf 3342687))) (node (node (node (lf 80999653353768227677749252) (lf 136351656640566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959840787) (lf 1053952272424058952) (lf 3959840787) (lf 3959840787)) (node (lf 6375989323) (lf 7674521149379438624776) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 50031738707987) (lf 774704905331245084) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 125352782200932) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711852233) (lf 7674512144379207122956) (lf 16711852233) (lf 16711852233)) (lf 3260681)) (node (node (lf 12013838499) (lf 8043618184630142189620) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8781559990880253329434) (lf 15369789635) (lf 15369789635)) (lf 3277113)) (node (node (lf 1400875) (lf 8043699252721969889338) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1130500274902138922) (lf 13490512069) (lf 13490512069)) (lf 16712016073) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 981879282806915079) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 9150611983537613340730) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 1130512370469748792) (lf 50033081294923) (lf 50033081294923)) (lf 1067481769849749676)) (node (node (lf 5435957261) (lf 123158724870216) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 1035944470044786772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 8781397851398063046664) (lf 123159329734856) (lf 123159329734856)) (lf 1117028512710705334)) (node (node (lf 86322065875085) (lf 1035913684658733084) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 1130504670667014152) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7231889365801174908940) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 15369347237) (lf 7896044233139708969014) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 1130512368456482842) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 8191210143922015158310) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 8634103152771341254720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491845314) (lf 1103509465208782916) (lf 128657491845314) (lf 128657491845314)) (lf 110621361578709332299202606)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1053959969005453398) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 7674728314962298044424) (lf 46734814781461) (lf 46734814781461)) (lf 8523735103)) (node (node (lf 1564833) (lf 900814490990870572) (lf 1564833) (lf 1564833)) (node (lf 105565935583414) (lf 1130494775330652172) (lf 105565935583414) (lf 105565935583414)) (node (lf 69825364418639) (lf 7231916391796985692180) (lf 69825364418639) (lf 69825364418639)) (lf 3326241)) (node (node (lf 15503646887) (lf 918834387998048310) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 1130525562998865952) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 8781532985775163473976) (lf 135805189808295) (lf 135805189808295)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 126455917625396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124826914795126800) (lf 963880279876485192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130305886822541) (lf 1130534363923857512) (lf 130305886822541) (lf 130305886822541)) (lf 1666396739890462770)) (node (node (lf 1237015) (lf 15301853284) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695604) (lf 1026943868799320160) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14430036119) (lf 5534689831825006821388) (lf 14430036119) (lf 14430036119)) (lf 3219847)) (node (node (lf 10625756967207516209168) (lf 9150611975841031946284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 869299194305118384) (lf 1130496974890811412) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025113761) (lf 8781478923887937257494) (lf 123710025113761) (lf 123710025113761)) (lf 3244337)) (node (node (lf 15637880997) (lf 100064014762038) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 1130496976098770982) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 8560181070686570725444) (lf 66527500738633) (lf 66527500738633)) (lf 3424613))) (node (node (node (lf 94568470126724) (lf 117660227125306) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148170899) (lf 954875278705459276) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 5903651732698609958920) (lf 7449862223) (lf 7449862223)) (lf 2040053)) (node (node (lf 10404369013426299748362) (lf 8486322014807327686684) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1414162721943142426) (lf 1117019159479058534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354475983060) (lf 5903633720499123699724) (lf 136354475983060) (lf 136354475983060)) (lf 3195149)) (node (node (lf 15235080355) (lf 900818889976905780) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 1130507970141470742) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 8560172043696106668064) (lf 15504007331) (lf 15504007331)) (lf 3473723)) (node (node (lf 32438747488291) (lf 9150503897146556252218) (lf 32438747488291) (lf 32438747488291)) (node (lf 128107132035271) (lf 1130512369530224682) (lf 128107132035271) (lf 128107132035271)) (lf 1630363545429098538) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p33818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1caa4abc24d00de1aac35484790bfa255c10287530dbe1c2c04b80a7171e14245df400b828a009400e86b30d5e38cc11b82010d5a1aac35481bb037a0cfc1a0808300fe05340a4813f0882043421f836703a2074c0058e6516f62dd45b88b851712085c2fe850912ad399635480551d0217f4732896b12ce18ac4b04e658bfa11e435586a91cca085c5c88bd917b614243288ad69ccb2ec45cb8b1d182e0284732400b80162de25e8cbd1162e0f8c5e94e81849a01bc6098bd51776313c10b80a708fe3902005cbaf17ee2e546028c01014e091c03680b308fe14240054e338d5a1aa474142018d661abc35686a9040238cc7388e81046e3a0e0bd82129d0308043568e831ce204fc5e28e3317ba0a8c15e8b8d00aa3a0407187190db61bc40e68b31005e3a26050805c9d0f05bc0378459089e3104629803d06da0062742c59f07993a060598145175139fe3568355056a0cfa713ce2704b939c65fa8e7f18363a041008e71044a3024124806f00ae1ab40a6814918ba2e3471b80970e1a1b8c3a48e4305460aa419f835518513a061008e7f183604fc5e286ad01422cc40a48e811d07099c19f4e818cea19a40f182c89cff38cc5ee8bf502da080410a86b30d5e1ab43548255046e084c00e8145175201b473f8e7d0156028c62c8e15166139fe71b814d18b939f612180570d5a025c720870d06821b8c19f8749054606c2719ce710402085435682270456302460d806f048205340a4813f18ba2e345e28e3700aa029c04b870d0dc61d247198bf51c8239ee7218e7986820a8c19f4e339ce208041138c0900de08ac60d8241029a317471b8149171a015409f8bc5014e025c38486db0eb6085412e813f178a39c4100822b18361ab41a0834d1c660cfa4a8c9510e8939167208e371c8939de1a6825c9ceb202c3a24e7196a60804737813f178a026c03586b30d5e39c4604823d029a05240a28c5d171a2ea408880551c6e396c04b824903862fd2739c80d0e4d39c65a982011cde04fc5e2809b00d6085435686ab0d52088c1098bdd004a00d40a28ba9022201dc37e86db0e4a05340a4843f18ba2e3462980b30a1203ea737c6b30d5e1ab4354823b1cdb08fc735c1750425080609f82009cd3202c3cc4e6788de016404b87090e1a1b6c37187b10f3a124429983c48f5b1c9c373c80d0e15002e07d87270e561b7c373870b0f5a025c005842a840308047278c0900de2f140a68149028a31745c68ba91c6e38ec0598e65013602840548b531662316401f80830882113c22c8c53188214241b680fb08561cac3fd87ac9ccb02cc02a806f0d5a1aac3548e5b012e07e40fd8a2901f2285439285350db6398e39a81569cb702cc02a8e5a9cc301bc120834d014e055404b8e3d0e69397e36d86f100b9397605980971cb71c24385870d0db61b7c37187350e4e1c740ab80fb0a660392242c0a700ae055439a87390e761b6c37186e70e121d1437a8761012e06cc032805d04c6167c1de84850062312c62c8e09188139660d88e578e3e1fec3a54e5581c60174729c71912a3202c37848f38e6e207e4068714840323cc355881f1c9e302435486730cd205340a48145027e31745c68ba9016608046298a8b12a1394601f8e1492a3312c27284d512a123ce4798e508fff20443ff4e518d561aa43398669029a05240a28c5d171a2ea42848c531516312c27284d512a9393e35686a9041d39360548c589c97113c21e4e498e4205c40d889538dd61d32479c6b30d621aac35486730cd205340a48145027e31745d48bc50a7614d42848e3b18a62a2c21e84e511e6254c09a844f0ad11fc640787f09c8f1d3404b86eb0e2139160a08c5c9c8705c40d84e4184ba38fe04b875b1c7b202c38448f58d561aa4055825d0eb61b6c384809708da11bc71a420197522f1471d8e3700da1acc35886ad0d561aa428489571262080447a80fb026a04cc393872b008e020c36f86e708821c2c3d6842b012e0db40548c4108b2316271dc10d021e04445b78b531c73011c03f4e378d561aa423d84771c6b312c5458c529c631b147184e33856a30a242bc8570d8e214a718c6cd12dd37ee354864c82fb05f40bf867c822f03d408b4769901e1da2401c68504f20a6a3e5c177004d1f2625484c28f8f200c32f47bf90121efa3c0c7cb0fb21e023ddc7bb10221f1a3b6c65f0f92202440146ef8eda1bbc3e184c28b0b008401185848ccb19c43328dfa9c5f0c5435d4e2d894e1302715c01b00460eba183c30702ea0832714c13f06bd2a3e1be843895170df421f4a898d0a0bac1888298950f2a1c54485cf0bb62a3a544ca930ba22a32543ca8b151217545434e278e8a3896405875a860f1ab4183478390161e0a711c3130d7538861ea869b07a5387e3cf8e1d8ff61c7a70dc5ab0b6219f20bcc30b04f60a620bbc17702f219f270cc6970a9d0a5e14b80d49c2f1a942824e15882a01a2709c40f00d11f3640587cc9c2302d406b4e0f8d521ab45144e0d90161ec22b2c5650d7515662ac86ba9c172c9c2848b2a9c030ddc7004e0987ea381e1ba83d49c0b10041ea4e03881a01a2700c44b087137fe20083d29bfb1004252419b8352066c0134dfb862a37e629686ba9bef05ec10547dd901e1f726fac5bd1be137ce3138629012d37c60bd81c09bdf14cc285c4ab0a152a16245848f1509) (ReplayFast.packedGroup 6 0x2f7c2fe8b7708f201c412386a91df62fcc32888e49df707a40ef8b191d162f1a0cacb7700aa11e403882470d5a1aa41078213042a06545e3813f1d8e2eb40538e8b163238fc0f4865117e53be65f685a718853bde40686fe9c7f38fc12f4ef5815602745f78e4b167d3bce35586a917262e842d38a8b173d1ffe2c6865f0ffe1f6a35ec6bd15b53bc6024807e9ddf01bc02b81711d7608143a3880d0ea53bb620080689d4b3a943a44eeb82ce0d9a774c0571d75399635686a91cca2bea773c6a912c2259431282b49dcb044404b80791dc71c2440586fc9dc300fc03f4edf8d5a1aa451286251441247635686ab15a6288c07a891c9dbb01a476dc6b30d6200fc02081369db300ac375806103661bc400b86db0f320f1a76bc47908fa310a375c7450e9a1b6c37586f10f423a7276ac70d012d3b4e04b87090e1a1b6c37186f10f3a3a7674e80609da3201c3ce4ecf8e9a1f543d04ecd8d5a1aa457d8a2303fa097a765c05700b22faa764c1b31d8b05ac1094ebb82e206ca4b7c14912dd101e2d185a71832101c6084e4b8d561aa47254e6583fa288a4b7cb7b1cca021c4b7820112ae002c5f082510ce219a40a68145027e305c5cb8bb1016602a40508c15163a3b1c75d81dd0b8630642d18ec49d8f1acc35686750cd20b241b3833e9d8b00fc02b86b30d5e1ab43548bcb02da06cc3a3874d0dbe1bac36e87a11d8a00941b48213003208dc01e808308b2303a762c6ab0d5210fc7028c1318223ab61b784d507993996100895700162f8412880570d5a1aa40a48145027e2dec5cb806d012e1c3437187491d5a0aa46058ebb1832168c0d9816b02e23992761c5a7078d3aee0ef81e91d853ab602b86ad0d5206c4721816b1ccb084c5fb496f8402255c0058be104a2015c7378b431c9e2fdc732896f0d5a0cfc0b8806b04a2015c35986ab0d521c2c38686df0dc61d4c3a481b30b46169c60c8c111516304c2fe820504362f2c0ef8e8d827e0d9a732c00b17c239bc7278bf702e22d0c100895704a2015c15181b10e921b8c386896f80d604fc04b809b1761255e35586a908f211f46098a8b182123c62fe836f0a1210c215ac6a912c60ad44b340938caa2384476863311c9002e1008e65001604fc04942b58c6625ba049ce6f1c9e1acc356809306ce0cfc15182bd029a051415a8e8d16850ad635986b1026a09340378ebb043202744788ead08fe015404b870d0dc61c744ab4093849a01bc7378e4f0d5a071415a81d1067e0d040a6814901263b0c7408b3b166e2cf47458b0c9d872ec45e58b1d1d162dea740c06f0432027400440938d561aa4049847908fe11f47408ec19516311a732c00b1cde393c73282009d7f1c740714ea9816605145ca48f1977e2e94754811111e1255e02a86ab0d52038c0738013016613544ab8ebd973e2a2c5d04ebb96762cdc5a88b39014e015423f80b31d453ae602a80a3012e1c2438686db0dc61bc438e8eb780ba000c071426184c2025a758c07704ba1bfc3aec80d0eb93a36126806f0d661ab41b38bb1067e026c15e814d028a2dec60b8b9708fe044472e49298d5a1aa44d3892903fa2762005c00b038a002c0248e3304021acc356814d0292051409f8367067e0a8c0e381c9037e3a345b98b7b16fa2e2c1a6865114853a36758847f0d660d9c74c80551d1a2ec45cb8bf7163a02cc12680a11d453ad675380969d1b015474c82471d1a3ad41a68eaf14860854328807f180e04347304eb580aa2e3c58a80b301463a8e75180969d67201c38e4a438d52290a758c6b306ce1aa460b8c5b1d521944521ca4f148e18cc5214eaf814e0d347204ead96e62df45c480a7069a11fc0044eab97720d3460f4ea9977e0d346124e8d848e2df45d98b9900aa02cc05380e31d1a3a9e38e8ea5900e1c32751c70f1c3a038a750c4d51559098638882611d3f1bac3b14e9d800e0f1a004c2470d561aa412e8e410eb6002402a80590db62de45c187511516081474dc5fd17093a66036806f17293a5e05580a316513a560928e389d27015414782d901c61dcc748c80b0e31002e35986af1c6608dc100814d0292051409f8e6500de09340058bcb16ea2e445d58bd9014e11fc72e8e8f821a043c03f804716b5002e1008e331cca0934037813f028a05240a686b30d5e08dc35586a90ce2198c0058bb1172e2dec60b847f1d162c7401f808300fe043472e80a9182a113c22c8c130b36303c2fe8509159607542c48c189cbb015472e4e8b80aa00bc0508e3d80ba022604b8e3d0de1002e1008e33001639940b7824d00de04fc0a28149029a1acc35782370d5a1aac35486710cd2085c0448e8b056a0cfc0e0834103a609742e0875b15161b6c3a882050bfa2e1402a8e809d17022435986ad06ce0cfc1518e8a81131aac3548089014e02ac4ab8bbd1c962eea745c24d00de1aac3548e8b171e2dcc5df80b300aa11fc4ab809717761c3454586e317721c7426a80e89d1709340378e8b0eb61b6c3848751040a3a341a6881d127a18dc04b4e8d96fa309402a847f012d3a2e12686ab0d52097412f834d0caa2df4611805512ae392c6104e65827e05140a4814d0d661ab45fb8b9516f230145d7824700da02cc02a847f014e025c384870d0db61b8c3ad871d1cca0d9c19f82a301c5399612386ad056a0cfc1a081d304c61944603472b8ff6)) (q (ReplayFast.packedGroup 6 0x1aac354843d188a1104737c02b00f13996403874898af087410c8bc898931ce461cc8070de92bee02b8efc92df01b457d48398d561aa423c847d0dbf2fb45458bea86af015404b8ea701d107be0598afa832b002c10086ab0d5219c4334896f029206540f78bed16ee3bd454585cb17d63b1c74b8bdf06ae04fc5d6435780de11f402a82471df62fcc32885a11cca38fa0f7c149001607bc76342b593ae18944ea41ef86ae06540a4820112de002c338866903de077c2e182b518a219442d188e0856b07740ef8057048e1aac3548a8b1cf61b6c15a8ee71cde392c36f8b01107218dc71f4a8d90221dea36fc6550ca2315a15ac6a90d562a2c36d8e971cf6091c15a86511dbe07f460346db8b46169c62442b5960220e4732863716362de47858a8c83df0d5c0ca896f0016080435986af0ce219a436f85c303de2f545ed8e970ca2168c11b8bc91cca3b9a0f7c6710cc61abc2cb81ef0d6630e436d8e97046e0ad43288623180e085c77342b5856a085c10e8bff1682301c2d3803f15de020c2c4845117f93a5e35686ab0d523c4a36dc16d00ae091c77c8c511d2e06cc32887450db61d6c09f825f014e2eea61cc6ab0d522a2c6288e970ca2168c15a8aef1cde162401f8c391cfb0fec03446df80ae0d5c0ca820112de091c35586a903d21b7c5458bd5164e05b4051802f1d2e3b3412f86231cf93b3602b86e38ebe1b8c37a805c9d2f085410b8bd79c9e300236fc1e9032a08044b78247001619c433485cb0dbe2f545e98b171cf611f42d38e9717ae19541f38b0114e217dc3628afe9d2f2c5c5e980570d56392c7008b3d17a23b6236fc20112de065402b8247001605b436f8b271df2028c0178e7d8366397c3a246df84020d5c36f86230c6623b236fc96f1cf605b400586690ce2172c02b8201048e1b7c0d94e7b8146027474b8e4b16191b7e3a286db0eb61bf44b786ab0d5239ec73e8e4b1c022c3421e8b2300d6087401b86de9cfb08044b782471652195412f8ecd042a393c58d4e7b8e8a1b6c48ec6f10ebb00bc02e46df888201ea1abc195029208044b7824700161ab435586a90cea19a41ab833f0592247436f8b77170a3c1c54581df17062dd42d382171ddd1b7e005896f029206541ab891d0cd219d4356833f05920a8c10086ab0d5219c402a8e7d1516172c36f875d1cf52bee0a28b928dbf002c33486710d521aac100896f032a1ab41ab833f054619d40a482c9123a015473e8a8b0b9601bc12381711c861d1c36f8753040a2bec3aec13f0eb92bee3548f0d1e0a096c62485a715f539f603782470d5219c43348bed02e2390c3a386df0ea6081410b8bd503be170c7828c50923b080435686a91cfa247410086ab0d5219c43348a8b0b961aa43558a8b0d5a19cc334814d087e139401282131e062f7a73ec6ad0d561aa47844357832a052435686ab0d520d5c73e8f09970a3c4c5bc4e7d86ae06540a4896f0016080435686ab0d5219c43348e7d1516172c7848bdf1e27084c012843e9e1f0aa44e94f098d521aac54586ad0ce619a40a6843f09ca00941098f0397fe30142d38abb89aa2aea73ec6ad0d5224766008bed041e084c09f821502d62eec0a280a7174201b40a68e7d08fe313a1abc00b02923b1c037819512de002c10086ab0d5219c433483570eba170c73d8f051e123144053891d151611f46244c458d561aa4545843d1696113c6224e7b8d561aa45f68bf3151619445f585a115f51d760378195029208044b7824700161aac354875d17da2ddc5d68a8b1df611f45f5475d92de07a412c81df00de065410082470d561aa473d821717aa2a2c5e9847d1239096605380a3162906564b7800b04020654781875d0bfa3c3c05380a304b20d5c78481e91629096678781950eba05c410085fd1e06015c038896f048e1ab4354833f05460ba472187470dbe1d4c10282591e2329243628a4a9e1f08043ae819508f201c448e896e9e1b1aa45208a430c56292a73dc17100ae1ab410287510ea61b6c36f875b0e8e39ec12e4f098d5219c433485c31e0a2f0a48ec057048e1ab404b87090e1a1b6c371875b0e92390c151833f0682194c131475d8eba3c0c0ca8057040211e4038896f048e24747278f09027e2ebc04b870d0dc61d247858b1b03d207746038bc90b4605b40d94f0b80ae025c38686e30e921c2436d86f11d162f2402e81df000a301c2d181b29e13393c0538a8d827e2eba48ecf03032a015c100847900e225bc12386b30d5e085448e823703be07746038b1b0ca2028c71f491d9cde08547818195040211e4038896f00161ab435586a90ce219a4109813f02d6051473e80a701462e3c58a81e90b862f0c32885a315a6247457d842500fa2a323aecf03032a080423c8071029225bc00586ad0d521d745bc820f042604fc10a816b16e6029c73e475d80e2091c35986af0d5207dc2fe81711e0e07a40ef8b1116ea08dc05182171dde08144b5862b0ea61d7412f4f078d5219c433485c317163c1632885a315f53c0e0a4800b1d8d3c0610b8b3c9dff010403449d98d5227744ec862b13a506560a4800b032a3b1e09f8ec69dfb00b402e41958402002c4b78149032a2f7c2fe86b30d5e1aa477e8bad06ae3bfc0ef8237178e085c4b586cb12753bfe35486710cd2170c5f98651160e1b2c5214efd8402002c4b78149032a) (ReplayFast.packedGroup 6 0x19a4354814d027e2e945c7829113920b240df81c31bf60652148c0550a7614f4073871f0ff61c3c3a580971c8602845c981c7162509de0ef82151c9e0aac13b877b10221d9c35586a9059e04fc0a48145029a2e3c5b88b951d322e940fc8f29162623a443988c905c614f44308e8b04de0a420efc2ab03be2e6c0a182fd0566303434781d7179e1b2c4e8468f83be0aac5cd82151c9e24a45fd42b38556077c5cd814316fe08547278bfb03f209dc3bd88110ece085c10c8b471e3a2d8c057871304de0a4416789288557077c13b877d10121dc43bd88110ece0854139868f028605145bf8e4f17f607e438a8be71e2230741558f3105653c460e281cb179e085c6064715828a08547278bfb00de050c5bf82a9183a1c5410b821b181a078c5908147027630cc5da8e8b08ee11ec2388afb988a30ba4c9cc2f08f230da38acc1d042a1aa43568bcf052207740eb8b21181a1c545a3821917f625ee0ba82108e2b028c78f814316fe3c745b180af15f63c5479042b3828605145bf8055042a198c33486a90d5a2f9c15982cf12f62f3c0e381730392070c59082110d4e303478f8bfb0146086402e8b470de63c744068b630e2a02bc79082d105a629224bdc2cf028a085435986630cea1aa435681870532083c5fd821b168e3c745b1828f10c125d635389928d1f09cc15181df04ee1df440487710ef620443b382150d521ab45cd8e4f067e2e5474c8149027e07e45b889750d1e25ec1548b9905d60d545cb8217052221824bdcb9b05461ab409f8b8f029a2e940a48b71067e1acc3548b9305660b3c1b381c3039a19245c88b13040211fc74549758d663ccc0c38975059e0aa41b381c3172525d63548b9905220bac4ca41df842a1aa435681df12ea0cb418f8a4b131a1aa418e82150cea1ab40a18f2d1512265410786630ce21abc3548b7917920abc153818f17be2fe457981d30b2d25d60ef831d0d6619d433486a91e220c8c4ba8f1b028625ea788c1df063a0bf40a18f1a92eb1aa44ba82e505d23c424bac6a91e4e277213bc6750cd21aa413b831d03be0bfc139826f1e36050c17e832312ea3cd40e28f19059a26d279ac1430d6619d433486a912f70b1c79789b492eb19d433486a912f63c6454482c712e925ee35986630cea1aa44bd89b505c60a6278dc2150d521ab44c6c20f1729077e18e821503f23c6c79a8f370646263479d8f29038a077c0eb8b1317262e9c5cb80530146390c10c874d0e8a2ce43ea880b00921be43ad82630cae2e8c0418459173a3cfe1f78f3d8062018279dc98d0cea19a43548f3b03860b144394f3b931a1acc33186750cd21aa41af89b5058a06fc0e48a410d4e2e9c52485d5148d263e2e88a48931b085435986630cea19c433486af0d522e4410b821b172e2ce44e882991e760b140df81cf0d4e2e9c2cb8f3d131a263c2e889929e7b2e6410a86b30d52063c1478a3f16ae3a541b04f3b97321acc35489b512ea0d841478e9516ad274633186710d5e1aa40f285971e7626d44e8818f1e313cee17282e312f6063c51f4f37863a198c33886af0d52277479b8b91042e2e5c79d81e505c63ce279dc6b30cc619d433886690d5e1aa41628299039e3ce64ca8597031e2bca79bc31d0d6619d433486a91e6e0b145cc81c3172e0d7c1a18a4a9e6f1aa40eb82e5172e292c12d8b069e6b3c6c18e86b30d520cb418f8a4b1e663cd40e281d717260d8c157813d16e13cd618e86b306be2e640e182a517253cce33186750ce21abc3548b911512085c4ca8b97031e2bcc2cb81e50be62e641698b089e370c7435986630cea19c435786a91e360cb418f8a4b1e5a2a244ca8f3105e22c2409d836303ca2c1c2cb8af3031e176c5ed4f318d663cbe09d83609e5b1aa435986630cd23cb41af81db160e1a9c3668b089e5b1acc0eb8f2b82760d8a78dc143063a0bf41918f1a9253050c17e82150cea19a44944f1b82860bf410a86750cd23c6c494c2c70d8e24a278dc14305fa1aa478d8f27936a0bc436289da9e371aa417282e90d8a292217ec6750cd21aa44ee82c705ca0ba452586d1161109de17d82fd04ee09cc13781f90e273c6c389814516263ca409f8f269e53078c0ee8b97042e2e42793cb8f173205245b8805501c61c6438f880b0ff61dcc3a582d91c860d345c981cd172d3c9677d81949e4704fc0994713842a2e6c5908f23168e050c5bf8f1d16c6015407187190e3e202c3fd87130e963c84721803917ce071c5e74f23843608645e781d918193c6e78d8b9b1e4604ec5da4f2381423c7c029821500ba1bc4379880b101a1d1438a8e4317ce3c845a3821b04322f3c0e18c0c9e431aac3568f1d16c60314086810b003601fa78ec6ab0d5a3c7278fc6ab0d5a00ac0168b4716c63c7605b811f02153c6e029806f028a05240a6813f16e22e945c780a101c61c6438f880b0ff61bc4387809708f611dc2388ecd17413c6617282eb12e93c5e22c80829e2b1c5440686f29e172e542fe8ba09c17382c5894f0982920b22783c24104862f7a782c59f0c893c0e356833f037e37ea36fc47b08ee1b7a780cf011e062cd40878b389e0704540888b569e032d645c7811316753bd677a8efb8d52192277ac25503293b9e07180b3015e2d5a76cc80b0ea1315e62b8f0116813b366228ec78056017274bc6ab0d5230045458bfe9cf7))) (q (q (ReplayFast.packedGroup 6 0x2de479ccf15166d3cde35586a908ee11ec5c28a8b17053cce09d814500a61aac35486ad055e3c7c5da80a100ba1bc4379880b101a1c2438c86ff1e66023c1218249181a2fec7278f15042608545a3802100ee3cd6086810a9e67051409d8bb50142051c61980530d561aa47998b63015e039426a8c2d151630bc0388477012d3cce0a2813b176a02840a38c3300a61aac3568f1d016e2d1c085806b021a025c23b847108f639ec6174f31981a0abc5bd4f2f9d661ca2796c29113c51b9e00c80970dce1b723abc71104061f543ab4f2b82920b12794c6a90d5a2f2c7358bf6856f0adc3de4f278d521e143c488070faa1d2438881b91e43025c2cf847f0c9a38da78dcf1b17512bce0ba8af29e370bdc6044f19887e304a3cac8070f291e8e3c587a29e2b1aa43568225041d3c0e35488391ddf19245fa4ee39dc6025a773c70b012d1eb617b80970f5a03e2706c097092e38343844e71805a014c050810f00be3c540624e25814204ec5d64e0f816202bc5c9814316ed37ee5fb82f718192d6e086811111b22d12579c6a90d5a088c1084a4998920552520c6c515ed28fe4ea832d16010bf633886690d520bf24eec2f701f1273e0298099139d2746015802d16b62cd446c8b60939f01dc02f898f98721c024bac0b301c525a62998ade92c31acc35786a90d5a084c11e495d88b2315249dc0530142055407189299d661ce2493c7b90f161c1a46cc22b1de123263ab80190faa1ba2442c1430d52051c324887397121b0c5c64861803600fc09c810a8f7b1ab41aa833e8ef70ffc250468f8e22025a29ecb9b02862dfa16ac80f0f79056635586a90d5a05640ef868f0a7a050c16a8c0d16fe015409d8bb5014e051c619877b17f6084c719802502ea2f9c21f8bcf048630bc03884771d5e38fc7458c1d164219240f48c370ca230d23bdc6a90ef621463248c368ef711fc3bd4831887e30ba3bdc24100de029c04b8eaf1c7e1c2c60e8651101a30d43a981d3040a05c45f34771983a19440e98c348e2b084c5fd42d582861acc16a87151e561d9a38ac6b30cea19a435782cd058e38cc0e282e5046e1cf216ac6b30cea19a435783410e7a0a4416682c71c660b52148c3410d521ab438a82911c1d1d463a88e2504b91d9e35486ad0ee11cf635486ad126625ac191893a8a7b1a3c5cd81df02b21acc39e8b930a7a0d7c1b182e50ecd1cf65cd86b30d521ab4719873d037e1dec499896b064624ec172835e8ef72e5c5cd86b30cc619a435786a9046e07140e4819f17320d7c3538ba7068628fc4c78a408e7b2e5c5cd86b30d5e1aa4356873d046e07145cc835f06861dc638a89e28e7b1aa4356873d12651d9e35586a9027a05040b28b71174a0abc4ee89c90a6a273a389c0570d521ab472181b11d8a2e5229ec68f0e2614f409e8b8e8e272e4c5cd86750cd21aa43568b71059a0abc38a89a48a7b2e4c02b81df172e1a3c5cd824502b21aac33a86690d521ab41a380a713c620c451a8a4b0e2a3904166853d02962e92347c1df028a3bd45cb42d5838a08da0efc15903be05140ac81df0d521ab416a833f04ce214216ac15905aa077c33186690d521a3c13383551c9e259c5ca8713039e06fc3538ba712c217544b447138d522e4c1248eef0b3e18ac3228e708d1f05640ef86630cea19c433486af0d52052434782c903ae07941748ba70b2e236447385db11c91a3e0a68ba502922dc409f8b8f038607347818e3317222c4c1008b951d3211fc1268e8a85ab077c33186750ce219a435786a90d5a25ac1338b07067e05140a487670ee20b220efc1df0cc619d433886690d5e1aa416a8b9b0e26099c38a868f06462c1c3b382c50ee3070c0e781bf174e165c57e85cf15e51d9e33186710d5e1aa40eb81e505d22e9c2cb8b090bb62bca347c1df05aa2e6c38982670e2a19d43348767037e0b140f2868f174d1d9e35486451e1a2ea2389c2d51736077c33186750ce219a435786a912d60c8c196893b124e0b944b382c50386073c0df8ba70b2e25842e7895c85ab077c33a86690d52050c16a81cb059a1c4c38a82670e7b25ac19689268e2b1aa438a831f065a292a38ac6a913ba0c8c4da471385aa079461a868f0d521b2c36a8b068d1f1aa4338866303ae1abc0f285970d1e072c3348a3f148e173c17e8a408d1f099c178896712ba176c4b442d582861acc79786750cd20b1c0ef86630ce21abc35482d5136a291c525832d16fe30741548be70386073c3538597186a29242ed8a3e85ab19d433482c703be1aa416a8323063e277216ac6750cd20b1c5bf82d50d5221ca16acc1d0d66198c33a86690d520aa416882d517ce070c0e7829912e90bf632485c28557201c3a48e4285230c9c4d2427783860b120acc15903bf1aa4356888482b3077c0a281df04ee0aac33a86690d5205644ee813f05223c22159c6cd160d0a4635986630cea19c435786a90522070c0e78b9105323ce2148c6b3032a0d9c7814159842a077c7278b9503f209dc74c82ab0522085c10d8b97167204fc5c7814916e201540ac87d50e9a390c5c981cd162602840178e8b00ba1bc4405814d0e322e9429f80e682b304fc5c78b7100aa19d433486ad0e421cf4773804700fe0434364815902ae0d04050833f162607341644291842a077c7278b9503f209dc74c82ab172205245b886ab0cea) (ReplayFast.packedGroup 6 0x7ee37f80e11d3a014c35586ad03f6042c0568e548dff026437f4efd8496090460641fb821a051402986a903f61bfc77e8097049609344284efd81c23a7409d80530e121c3440588070e6a1c7407180af139e3bf4613c6d702ad273e59d8f1d16b11bfe077815902761aa405080a5177a2cec7258f65177507ee08680ef02b2014c04c86ff03f638f237fc0990792038474e814500a601dc4e787010dfe0f74403880d0e3a1c2c073809709a61354125824d185a30dc3ccc5bd07b10f2671980e11d3a04ec0a3814500a630cc5df8c05014201bc12583c9012e1c24386880b100e1cd438e8efd068a0d1c61281cb182d0f260a386ab0d523dc46278a8b188e11f43248c5c81c33a740d6813b028e051402986ab0d520a8c6138bf118662efc71982a701423014612806f049607145ec802f02de3a2c02e86f110161e6436c8f71189e2a2c21f8c47004a0da41bb81c1003230f42cf80e107c60f227b8c6a908ea11e46238c5d1edf16f43264f6d98ba3dae2fe8c4e984f06b409d814500a61aac35486ad184e38945f38bad0dbe3d7c7b38bdf1c9e084c10a8021004a042c21f810d17da01c47b5880d0dfe01dc59f8f1517c20d1c1228e409ed71c2c39b8097064a05527b3c1ad1ebe1b7c0a28be71c4a014c037824b1c793d7e015802d167e3c745ae4f3f80a63cfa36fc6ab0d521b7a613c6a9184e3a2623f86491c6d309e09d814500a6309c3cc880b0de23d7c0178f671d122ed27b3cf5f005e309c3cc880b0de238cc09d80531ece3a245d74f6984a630227b3cc270f3a201c3868e9d0276014c02d806f04963d9c04b80a104b2072c5d84f658bfa3d2a7afcc270f3a201c386813b028a014c7af82cf038a3d745e78bab00de092c7b24f5f984e1e74403870d1c663a7409d81451ec63d7c0378f67179d3d7e0a28e9d1c663d8c15180ef02b21aa40b981c103923d7c79d85fd0c923d5a7b3c053054e092c5d98f658142025a7b1cbfb054e2fe27b0c34704c53d7e35586710cd21aa45458f5b8c92170279dcc2f054e3082613c2a31d3a051402986ab0d523cec74282a71eb62f440b981c5038230840e4859f151610fc6138c1f06d20fa41e34bd180a6016c35586a917aa2a2c21f8bd306d20ddc26a8bd107893d767198bf9038a2f227adce9d00a605141518f3b1d0a0a9c71986ab0d523d745fc8c011d2e074c21f84d5180e0da47ad4e858d561aa46178a8b087e30b4012836909aa3a140e04f5d80de3cec74e813b00a61aac35482a704963a2c5d98bbb03a62a2c21f8bc317720da426a8f5b87d20f127acc4d5141d3cee7198e9d01de056409d814500e23cec2fe8bfb175e0a9c1298bf9038a3d567458bc89e770a8c74e814500a63cec7aa859f1d5a3d5c2de8c2d17a60a9c0e28c1e9eaf30dc5ee82a7038a30a27aac6a9038219340b98bdc9e7701c47198e9d027605143548f550c9a01c471980530b3e3ab42de8c2d17723cec5ff4f55986e2f146048f3b84963a2a74ec1ad01de056409d8147028a050c0298b7716e62dfc5c48e3301423cdc5bc806f0496025c384870d1016201c378879d1e760a8c7aa8b850bfa3a745c64f5580a61aac3548a8b087e2e0c012836906ee07045c0859f1e870f8c1e34f3b8286051c5c48f37028a2dfc0d68b771c662de4125813b16e60284029806f012e1c3c3fd87870e1a201c3ce870910161bc474e8b8d0d860cd41a2834716fa072c5bd4e9d80a61aa432685bd1046167c5c18b8b07d23a72413c553092d208e35485af0c9906b609d8147028a050c029882710462dcc5bf8b890142093c79b81ad1e76025c38688070e923b1635486ad1c8606c47628b78835b050c0a2882316fe093c09d8b730142209c33a8669035a0b34077815900a61acc1b18b7b068e208444248238276016c4118f43014209645d84f43904e3d0c7a9c24f1e9d3d4635486ad1c8606c47628bae9e9f014c75b87d50e9a06c400980051ca9208e413814700a61aa43568f43049e3d3c4118eb70faa1d3472181b11d8a301275bc0530df21c8475b4f4f9e86093c413813b00a6028404c8b3b1e3a3c545ac8baf015e390c790ce5701c5208e7a1824f104e014c35488230ff61c3c3a581b1036e003c7904f4d88fe38da411cf43049e209c0a181450cea19a40d682cd01de056409d80530d523d347a28f4f104619244ef8bc50c4637cc752cea5036d3d3e09d86a90d863d2a7a6c73b0e3e3d0c4138143028a19d433481ad059a04ec35586a9139a3d243618efd1e9719245e24f43904e050c0a286750cd206b4166813b028e014c35586ad1e3e2ed461980a100ba1bc437a86f71016201c3fd87190e723d1407180e7139a02b429b8f429e931aac35689cd064626827a3cbbb15162ee27a2c73b0e3e014c35586ad01c6039c05685331e87042c08681569e6b025c19a870f1e671fec3c34efd80a61aac35680e302aa02b479a48279e6603bc0ac813b028a050c02986b30d5a2dcc5bf80a1049e3bf41b18f31068e2214413832d106922160a1813b16e605145bf8347028e2e2479b86ad1c8208547278b7903fa22144f34f418c922e3277ec1431dfa2cdc015814717123cdc0a28b7f049e04ec5b980a100a63cec71e4e5f9cbe1c2277ec143028e2e2479b814516fe093c09d8b730142014c79d80970e12202c3788f1d1dfa2d5279dc06f00d6)) (q (ReplayFast.packedGroup 6 0x2840aa810d02ba263435681fb05460cfc359815110720d9c0a680e100a60a5c03680b302223d7c072875f0ec62d6c40387d5182e2d445ec86f50e22090c024808100ba019404b80310906257461e429797222e945ad80e5015a02bc5ab804d052d263635688390142038402986a90dc61bc437a880b100e1c6439c875f02ba05547af8b970486097410a821713193d7e086814d0166043c08880e516b6305c5a88b6d0486097472dc2151c712d6e35585330a6e233a41cc1fb05520a8c0a680a101c2014c3de8b99184a01b40598839179a00bc0b686e30de21bd440588070db21c6439c801901ca05741b484d309aa154c60f8c2307fa0f4a41cc0e1173201b4050805315e62d6c5fc81551cb6092439d80970ff611c423b847b0e0639ec61046e380a61d720d6c0890142038402981ad0dc6389441c8b9b181a02cc4ba893b0e320434088880b1cde2d1c378805f11b200bc5e74839835a1b8c0508f528dc706b40a880df01c2053c04480a100a62e4c5f380b312ea20e449d871d167e0434087880716ba1e1471c86e317be3ad6125883785ee0cba0d6c15101be03840a780890142014c0d68b9317ce20e459f8eb5021a043c5ae8e390dc620dc0708b9317ce2f7c17b86b30d5a0d8c43d46e3842a014c78a822717c22f1c122802f0dc60972763cc390ebd3ad641c8b3f01c22e4c04480a100a61aa4356815507761cec19582f70ff62f7c3b0820f1e2a085412e8be0907303845c9806d0112028402986a90d5a04440aa83bb0e760bdc3fd8bdf0e06083c10a802b00ed20de03686a91e2a23645ef8bc704960bdc0b783bb021e2d7471c8215040619243a98bf5101a20e477343bb816601b474480f8835b054407080a100a61acc35882a9055e2e6c60e871500da02cc0d6810d026a3ad40aa83630e721cec78a88070ff62fec37086f50e3a1c3c12480e5012e134c41b805f00320f741dd836907a630b241bc02f03ae2f3a0d6c0e1055e2e6c03687150142037c0298e6f1d8e30c47af8029005600bc0188b47179e30ac03f808111b208542288f31185e090c2368e408113028406f80e100a61ab41a081ad05460cfc41b82af173601b475a8e6f0e2a3b1c6188f5f005200ac0178031168e2f3c615808111b211447988c2f048611b404480649ebf03845cd80b300da028402986ab0d52017c378880b0db21c6400c80e506d2134c21f8c2f06da0dbc6158c2d1e7b0fdc1e94ec79cde03845cd80b300da054406f814f0142014c35586a91e0e017c378880b0db21c6400c80e506d2134c21f854f185e15447634f07805200ac0188b471e8a30aa763c0e1173601b4050805300be1bc437a880b100e1b6439c801902ae0db47af8c2a8e2b1aa4356816b02e21c52737c15101be03840a786ab07ba3c1c6188e6f18560f8c61684d91d8d3c1e1f38f0709b230b2737c0e1173602cc036815101be053c05080531e7a039438c880b0dfa1cd47af81570aa2127c22084591cde2d1a7afc10f02222d8c5a380471e8b11640404f3d8d56134c763c55b0a9d3ad607086ad05460cfc1578b9b0166054406f814f0142014c355810d1d8e055c39c88070dea1c7475a80e509a6153c7838f1f8ab630c2783c3dd07ce0fb46168c2b1e070dd41e94ec78d661ac40a880e1026a1ab4151833f055e2e6c05980df029e014c35585510a9e134c072871910161bc475a83dd09b230b41f183e7185630c475fc459093d3ad60508e9d80a60192744c6ab0e521c9c403880d0e3a1cdc0728e5f82ae134c72ac5510a9d20de1a086ad035a0a8c19f8be7063e0c9c44441ad8142038402981ad03f62e4c03689750e321c7c40587fb0de21c3c7818097106e1d745e348378142014c02e802900562cfc46c807f17c2089c78346ff805639520fdc0a101c238940fd8b97106e2e4457986ff172920de05080e100a61aa40b68f4f1d6e09443ea8ba90e9a397a0fdce2503f6028402989750e32202c37888371d8e2d0a712c0a104863d3a41bc05312ea1c7c3fd874b0e32202c37880a10d5220dc7a7805d04a200140178e251cbf3c140da4e55822201da712cc0915e62f7241bc0a10dff09247a743c98c9a306a0d6c1ad0d661ac40a880e1026a07ee02981fb12ea1c6440586f10e3e1fec3a580a100a61aa47a7805d048609241288005005e3ca40da8f150b3e193460441fb814203847a7824304922e5c78a8b94835b1acc358815101c204d408680a101be014c35586a9172601b405989750e321c7c38e880b0ff6201c378870f0e5203e407d81ad17da2a2c21e8e4b08a22fac5f78be907ce3cf20d6c06d0cea19a42848bf1029a0b345f382910642109c04b40e18d5619d433486a90d5a050c0a28147027606b474e80e103f60b347128be717e22eb47af8f6717be393c109821500420094085843f021a2fb403883c9068e3d245f08f451e2a1fec59f870300ed0f267af8e2502aa24ec39d8e0f0ff62d743818f1d00ee2cfa0fdce9d0276051c0a186a91c660f2437f8e8903f51bfe35886ab0cd21aa4339806f00d601c45d78b4118023a5c5458e4b09aa13942b48c030aa620da0fdce3301c23a7409d814500a607ec5fd8baf0142395404b870d0dfe201c0018ebe9cab38cc35482530c92302237fc13b1c662ebc05080531cbd07ee37f80e11d3a051402981fb00063c7c071824b1d69) (q (ReplayFast.packedGroup 6 0x2ddc14b80e116e201b40a68b7f049e05045b980a10cea19a416680530d561aa404481b30b3e0ab43268b7b171a169c5c18a8b170a11e404b87090e16202c40686fd0ea607ec5bc82f70bfa0822156c29701c22dc40368b7f0d6609541b187671df62e3431a878c852f1aa4356816b02e2084c5bc408980a601940a5814d16fe03845b88b7702822dcc050808900da093c33a8669059a1acc354874d0e8a1f5440587110eb60a5c798836304c61d9c6f98f40852f052c032814116e602840708b7100da2ddc0a68b7f049e014c3a687d50e22025c3a488070f0a1d5438286a903f62de40b882f70666082431b8f4083f703840a58b7100da05045b980a10d521ab41078f15042a1bfc59b408980da093c35586a90d5a3b143a687490faa201c3888785012e0cbc17b8b790426009421f8b8508f23d02032c0530cea19a406f806501120a5c156831d049e0abc16683710ec6203c04c81fb02821b7c7a88b3b0e923c544038baf0f0a20da0fdc2af049e0c7406f80e100a6053c0fd8c1716a23c544ba8e49180907ee05982af049e014c35486ad03f60bdc41c81b70362167c0b5816d0c9a084c7948bc918122d0436188d902c226e241cc6ab0e9a1d243ea88070e421e1407483350a6e14ec0d681651385203e1578f5290031aac354847908fa3d1a3b1c06501120a5c15682af01be19d4334831d059a0dc4029825501463bec3b186df1002317236fc2af06e20c7435986a902820d8c0d686df13692006036824f0d521ab44008c0505ee26a441c89a490031aac35486ad0426083c0128215087e390423c8c4e8ec7014c12782af01463bec1b8806d01c21d8c0fd88010d8611fc79a48018d521ab47228f1b0e5b08541074371849e0384354862d0e261d244038785066a1b0c3248ba8855b03841568b9b00ca2ed404480df0cea19a416682b112ba0a5c4cf82a9183a1cb41b88efb186d0dc61548c1d01c22e6c036871501be014c35586a904a211fc3c68f31100206cc3a687d50e221e8404b8371013230bc5a385091e2a28d42fe8bfa9003168c0f28c348f1b094402980a3012e1c24386880b100e1d6c3a482630366188c2cf8f0c8e5b03845cd806d00a61aa4356816106ba3cc405182431df630dc23f8e41042a083c5fd8e81042e2d1c7788bce855b019404480e10d5204fc5c7898d12de03845c786a90ec60aa45d98355055a3d2a1b9c213175d0ab63108194852f0194070829705620ab45cd813f171d0ac60a0814d17690ab606f8065052e25741a080890cea19a4354898d059a214438a80b300da014c35586a9055a30c40528471012e1c24385870d1016203440386f10dba1c9c3d487490366167c3268c370b4e30b45458c2f0a1203ec08682b106d2001c1a8c3d505e70f7403042b180a600642158029005611040408b46855b2ed44cf82a9183a0ac4156871501660d0402982f303661d343ea87a106e230bc23b850906a10dc635586a9151610fc616836909aa11ec1e642f38d62198c35486730b3e193461b85a30b4e30d461683ff1c12159c35281691c2e0bcc06884d086a301b402987110dd21cb404b80fb01460434783835100321e341b88373101e200432f499f8e2a02cc03680530d561aa44cf81b10e9a1f54388872101d213546168a8b185e11dc2848097139a029429b8c310ace270a4cfc6a910a30944428498d8112019435486ad027e0cfc151876312df09447a5476380a63d443a687d50ec52576619813f177d0a5e04480df0cea19a418e82cd052d20e641c81b70e9a1f5438880970c6e3bec62e48398d52167c319864d18b91d8e39089748dbf0abc12786de8e33085410146df828202cc03680530d561c645dc86df177a156c2a784d301d21c7c3fd874b1ea11b7e0a08053014a11bc36f4719828201b402986ab0d522a2c26c8bbb0a9e109c2ad8bbd014a1b7e04b870d100e1d247a8462d974a05045c74297855e0a5a242c56709070ff4252429783f60c8c43c41fb8d5a219a044c06501be038435586750cd21aa4356867317262eb409f8141059a2f9c5f8808903de14245f68a8b087e2fac272802509aa084c5ef82f7133e0c9c50741ef8d561ab47a4831f064e286a044c6a901123bba0d6c6ab0d5a26bc51c832d13c102260328bad02822fc409f8be701c22e4c35686c301122f7c17b8888811301945d6814117e2037c09f8be70d86094c36f86750cd20b340708b9300da014c35586a90d5a084c1078025042a10fc5f68509147227341538be506ba2f840518e4080cb038435680a1011206b40a68065172625bc5f881fb03de0a8c19f8efb17ea099c36f86a90d5a083c5ef824d1cba0434087811116ba38e459f41ef83f602240d68065029a2fc436f81ef12de03845c980a100a61aa44ba893b0e3e04443fd8b3f0e1e3c5404b8bdf049a3bba0fdcf25035901960a680a100a620e44c681fb0e721cec40387fb0dea1c743a4870f0ec20174029800301ca134c050805300ca0f7414b8f29182e092475d84d50b3e0f6460842978056001400080290142014c35482430906098c04b81b3021a18b4324848483f720e40a680a100a605740aa810d03f61c6438f880b0ff61bc43ad870f0e9601740148001000a00ac0188483182e154c14b44838d52090c12e8263012e06cc10a862d00fe19245a942979686303c7a28c1483f7) (ReplayFast.packedGroup 6 0x85c61a81c9179d096e12d86a90c92019471980e10d5a24744f187671e3606fc786491d84b60854354864900ca38cc07080530d561ab448e89e113ce18945d48c091c76085c10c8bdd16a607240e28c5f1852195c62c8e611c96109c629491d8d52192407080651c663a640298f1b03fa37cc3288709180e0724405891d179123de359815100ca1aa4324800b06c638cc07086ab0d5a23dc4c68a4f146e279452381fd18122e545fd86c301ee03d41968c05029624ec5bc498d9c660d1c1a68bfb1e22307247bc0651c661aa4324800b0dfe1acc0a8836301c2014c35886af133e0d1c4c68b9b00e6044409a823b11ed267e74c86a90d5a098452789e5148e18dc78d8c36931b0d1c61b898d08e611e423e8afa931b03840328e331d32014c71f496f9dae312c23a8c5290a330cc0a58b7e90731c2404b48359c9630ba3c6c34705ee24b237fcefd048a2fea1b9c0971c7e1c24405875b1ec22fec10b8bce80cb1aa4324806486a31aac354847708f63af214bc6a90d5a05ac0b8837281131aac354847708f630bc5458c2c80cb01940a4808904bf097c128825317cd097e5fa824f186d022614b8065027a052404480e100a61aa4356825f17ea2ea45e28c3718ba38dc03680970e12202c37883511812084c0ba86e317b90d460708ba900da014c71b80970e1620343a987270d561aa417b81710406085471d80f901fa0054001850918a62a2c21e843f189611041bb8ee518822d4c1f18e4b1cce316212fc29700ca052404480e10d561aa412f8bf118662e941a88c0505ee1bfc23c847d0e0b3b0462746ff86a230140b880e1174a01b402986ab0d52025c385870d101a201c3a9879d041217f46278a8b087e311c1b483770b4e1b7e7a18c3c86a303845d2806d00a61aac35486ad042600940b58175087e2f64627802f08f218d404b859f0b4e1c24623880b06a1097e14b8065027a052402986b30d5611fc37f83630dbe20d403680970e1a201c3ce870504be2eb45f38bed17c21b0c3c6425f84be1acc0a4813d06c61aac35486ad02d605b438a82131e521b0c5d78c010f1b0d1c2848a3884bf11fc029806d012e1c3c3fd87d30e1a201c3a4870910161d6c3598149027a0d8c31a81b10b4e0a8c12f86c310721e345dd850903dd097e2cf847f0d521ab46178c2d17f630342848213041e009410a83db04be134c315854490731b0c3c68347107207ba3c6c06d08fe1aac51c878d1073142460948358d6601940a4813d06c611fc07086a90d5a2e4c5cd8b8f172e2e543618347042620d40b5878c8dbf1acc0328149027a1bfc1b1847f01c201bc36f8b9317362e3c5cb8171068e1e3237fc47f052e038402986ab0d521bfc0ac8b9310723a645ca8f0b012e17f4545843f0e1a3bcc5cf836906ee201c5ce879d1e8520e607080530d521ab41098f15004a05ac59c806b0056025c31a87090b3e169c4058b9f06a31bc41a846ff88fe0a5c032813d0292014c35486ad00da025c386870f100e1fec3ce87490fa61b7c38286ff175a2ed45dd8baf0d861424109854500423d4426982a301d91bfe23f829700a601b404b870d100e1e7436f87050e1e1fec3e9870910161bc437e806502921aa4356883912de1b0c42885091802083c78a82150dfe2d324b7c06d0d521ab45fd820f1e2a085437f8b4690a30a5c032813d0a8615442a9885117fe120c601485181c21acc35886ab1e2a2bcc09a891b02221b8c59e483988fe0a5c029806d012e1c34403879d0dbe1c1438787fb0fa601940a486710cd20ee42e5883917ce2fb42aac6c30a1215542a1483988fe014c03680970e1a201c3a486a90d5a169c76487638d562fec60086c30a122b52382c0530d561aa4356841d087e00941b4837704262ff45ef87631d2d1b7e23f829700a601b404b870f0ff61e1c38688070e921e74384880b0dfa019409e81490d5619c433486a90dbe2a2c21e843f0b9611041b4870506ee1204725883912de21445a581111cf525be0368be9167e00c4088807890a3014c2d38eba9073014c5d68bb9176e1d8e2d38f428e0b1aac3548065029204f423f805300da025c38787fb0f0e1b7c21f836915161c34403879d0e0a2eb45de8bb907ce3b0a382c08900ca04f435885690d521aac0a4847f00a601b404b870f0ff61e1c36f843d08822a2c384880b0f621bf435687050d860bdc1998a25143a054c2a98e7b0b4e2fba382cc31185a154c1f384908dbf1aac35481fb0dbe0dc461746df8d860bdc1a5833283f71aac35486ad03f62ed235ec5fd14290a5e032813d0292022407086ab0d521ab405080a3013202945c78bb5177e2f145d88b3b177a3c547258baf03f72eec17b85fd0a122852032c08900ca038402986a90d5a2dc45bb8b8900da0a5c79b81fb16f2084c0128efb171a094435e86350146026479c8b7a8d7b167c2d385a317062e2c20183d48c6b391c0d941fb80ca1aa47a0806516ee09240448b891e6e03845b886ab0d5207ec5c283718a120ab62fe86bc83f70a5c02986ab0d522a2c21f8b8306d20ddc2d38b8107c60f1c3d087d50e9a06ca044c06502962ddc0a68b7f02822dcc33a8669059a1aa4044829103de3d041a28b7d068e2dec14b80e116e201b412780a100a607ec3a687d50e221be404b842708e611f47668b8483f7093c0d985a303ca2e2a044c0650296))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac1048f6d05ee2434507836f16b523de0a0813d1df6255c5ab82f711ee03840328e331d32208c029898d012e1c2c4068727004e02b407f8a4b141e14245adc6c318a5292e77d895716ae0bdc07080651c663a644118053131a025c385880d0e4e23dc01380ad01f204347a2870d100e1c743d4875316b6313c5a8836f171523de77d895716ae03840328e331d32208c029898d012e1c34403871d0e1620343d487530e4e0ee433886a90d5a19cc00f8369070a292c17b890d16b623dc0a08be891ef0bdc35486ad11ee052c5f4c801189d23de17b80e1063a1aa4356814f11ee20045c248f785ee03840328e331d32014c04b870d100e1c74385880d0f521d4c39380b301f204347a288f716762eec5c5c5fd040e01d421648f78012019402988f696b70bdc004806500a631740a0814b178a2e3447b83bb021a3d12486c2f707721aac33486ad0ce614c4486813d09ca283c3618b8d18a613542848a0c941f19cc29886690772139435586ad1436283c28484d517092d5e0328e3301c22d160ac8f0b1751243618e890d021a3d145a2811103f62f125a2cb4d16a6142457dc5fd0861243617b86b30d621ab407e80f90a12004c62982030d8608544868f170269292e33883b912ae19cc1c2801f01c201947198e991046014c77d898d012e1c3c3fd87d30e1a201c38e870910161cd46048b951802267c5d78a4708b202040868555946e15546024a3781c201947198b9500a628da523c0651c662ebc0708b9500a61acc3588b41026a04444da8c05146f052c5bc897507760c7c0aa49b58d561b0c284891a933f04f40a08b79180a135436185090a8926361258f6892af208c77d80e100ca38cc74c80530d561aa421e843f0896392c220895718122ff4129895d9276025a4abc369003e008c4118efb01c201947198e9900a6092c04b8957127631045ce8b490d860bdc015895d1dca04f45db495d8a620ee433486ad0ce613947ac8b8092771c2440586f100a624ea4abc0e100ca38cc74c882300a6092c04b870910161bc44ab8141127630f24abc0e100ca38cc74c882300a6092c04b870910161e4437e86b30d6204d44ab8bb7167600c41f1839300f212f406b8f0092af092c41180e100ca38cc74c805312ae052c5d28c3d12ba2d424abc24b063a208c07080651c663a64029814f12ae2e0459b8b7112bb00c4772495781c201947198e991046014c12580970e1a201c38e870910161bc400488f7173a24ee018891d87c6017a47bc2f712ea0eec153811103962d12411cefb0772019471980e100a611f423d846f12de2ea4604820118ba31647258c370282052c5a982f7178a2e3408883ba87930ac44ae400b98721ed2004c06501c2014c3548009172e0f246068149029a002c5bd8c170c9a208c38280b30b3e306460883e908f613540728e1f07950f2600486a90792255c3248c1a87930194719800917ee03845cb82f70d561aa435683c918222a2c6098705183620062fe86bf14511c163548f6e8dbf092c17b8015002e03fc2148208879303840328e331d3200245fb824b00a6025c38688070f3a1aac35486df18320fa41e483c706d20dbc78c43c98d52167c2d083c88dbf1c3c3fd87870e1a201c38e80e100122e5c0328e3317ee0bdc02986b30d5e208c60d86df17621c1460b814b16f602cc07183bb054e0434087811118162d845a181c5046e38e2382ce3317ee092c17b86c306660d140e98c0a8dbf0ee433486ad0ce604f40a08b7b09ca305c1b8c4d50d86283a004c6a90c92002212dc3e900a63b4a004c25b01c201947198e9900a61aac354800b0dfe00241588bb5173630dc5fd8c33027a2dfc05983710ee1002640080651c66002c37f825b01c23a6402986b30d521ab447b862d012e00243868b8f175e0d8c40382f713ce278c3ce85fd0dbd18b623c87048013050409e825b00ca002c71986ff100223dc0708e9900a6025c384870f10161fec3ad878700121b0c3168c0517120bdc19782a7184a07144188bd8801303840328e331d32002c37f8053012e1c3c3fd8787027a2004199800916f20bdc5b8400981c201947198e9900161bfc02980970e1e1fec3c38801066a0ccc384880b0de204f412d88f7054e00243ae8f5c801303840328e331d320bdc0ac81fd001123de07080651c663a640298bc518123c6c09e8141171a317471b80970e121c3c40587fb0eb61e1c1978f571063085c12e480180a60384032825b001638cc37f834910611b7e38280530d561aa436186330dbe05045dd8a8b087e2ee41b48377078e0f8c5db46df80a61aac3548c4f151610fc623836906ee1b7a382c6ab0d52200423f847d02821c1247aca8b189d20c67198e990d561aa41588bb5173630dc5fd8c33027a2dfc05987710bfa14243c6c6cb15b51dc604480970e1a201c3ce86ab0d5230bc7428a8b054630b426a83568c4f01947198bfb01c23a6402986ab0d5200bc0b78019040a0da42fe883084b701943548649001623dc12d8347069a1dc461b425b80ca1aa4324800b0d6605441b188f704b638cc37f80e11d32014c35586af0d5a24743138ba918123c6c3c689e113c608ec72088f5084e31647258c528c4f03840328e331d32014c313491d81c201947198e9900a630dc313ce410d52189c3188a4a84b71aa432480651c66096c61b8bfb0ca2) (ReplayFast.packedGroup 6 0x1aac33486a90ce603d4078891d02a204f409f814107922dfc2728bfb186e13541268aad0bfa1dc248ec627029a3bec313820102920ee40328e330d5619a4354867309ca23dc486c24d16f2301426a8aad0c722ac247bc62702920024032810d0aaa208c0708e331d32014c04b87090e1a202c40386f10e3a21cc088875d181e13545a888d91d162f623aec053166e23643ae8b7490e7014c1e48b7309aa0392313c10d0aaa208c77d800901c201947198e9900a62fec61b8bb5049a043c088809716c62d1c38588d91c7220345e782150dba1d4c313455590463bec00480e100ca38cc74c8053131a025c385870d0e1e203440387fb0e4e1d4c3ce87d30aaa255c47b813d028221cc486891d01f22cf400980b10166080c5aa821503863a545ba821b166d24760a0813d00ca38cc07080530d561aa478d82f7133e300c5bc8c0518020f9c26a843f06d20f12439ce990d561ab448e8a1b01fe02cc439491d9e360bdc5bc8c050d8613542a2490d821a03840328e331d32208c0298efb131a025c4ab88f7028204f42aa870d100e1e74385880d0ea61c9c00480f5167a24744ae81c3121a2d2410a820317a205bc5ba4b498d621aac35786a900fe021400f804b087e1182486c6730cd20ee427286ad121a2d4c1b88b3692bb19cc33483b909ca1ab40398113121a2dbc1b88b54923b01940708e331d3200244118efb131a014c04b895711ee04f40a08b3d12ba155438688070f3a1c2c40687530d621aac35786a903862e2c5ad8c1917b62f4410a8e39169224742334bd181c201947198e990406081c0b78bdd17b217f45e84b8b80ca002477d80e11c663a644118053131a025c4ab88f703861acc3578073047a2e2c0b28268971701941dc8efb01c238cc74c882300a6263404b895711ee04f4015814112ba19cc33484e50aaa2e2c1ee83e71876133427e4b8b81c201947198e991046014c77d898d16cb025c384880b0de2018259ec6730cd20ee427286ad18122de41b88c0492af3bec07086ab0d522d5c21f893b06ee2e7247bc55501c201947198e991046014c77d898d012e1c3c3fd87d30e1a201c38e870910161cd447b8b3d1812300c5d78957146e301436185530a852cf647b80e100ca38cc74c882300a63bec4c680970e1620343a987270e12202c378800905ee03e40098203042a2e2a4abc8f70aaa03840328e331d32208c0298efb131a025c38688070e3a1c2440587b10e6a1aac3548c03175e0f9c51b8c050a12154c6008491088210f247bc0e100ca38cc74c882300a63bec4c680970e1620343a98727021a255c47b8f0113a20bdc4ae80ff002602c41018b65042a292e025807e93a32ebc0878b5e91ef255c086855501c201947198e991046014c77d898d012e1c2c40687530e4e00244e882f711ee03fc5f4801316b6080c10a807f14960f9c5a749d1821a155407080651c663a6441180531df6263404b870910161bc40048c03175e0f9c0888b4111b22f24017805e92af043407080651c663a6441180531df6263404b870b101a1d4c004825501ea23dc5f48957000a00bc4e88bc9167a396c10149578aaa03840328e331d32208c0298efb131a025c384880b0de2255c2a88c3d177a0f9c02f4c3d81c201947198e991046014c77d898d012e1c244058735069605724abc0651c66038474c8efb131a208c02980970e1620343a980f500121c3440388f717d203cc086871d0d56255c0a5854f09a630f462080e516e531060878c0f16a930f607080651c663a646078c1996f22cdc5ba8e390e3305bc38c4c0f80a603925f4c111175e2eac0b7821b0405255e0048efb01c2155407a88f7021a0c740a78957021e04445f486ad16d62dbc5b685530d8628725f4c00900ca1acc3318675016a2d6c06a81cb05312f6e35586a9087a02045a6850916a12d6e0328e331df6263441180e11d32013c023895d1691255e0328e331df6263418e882301c23a6435586a9178a2ebc5df895d03f62edc48ec377087d23de0e180648aab03840328e331d32208c0298efb131a025c38787fb0fa61c34403871d0e12202c39a895716ae23dc6048c01133e2ebc52385550e12202c378800900ca38cc029810d021e23645af8bc9008e00bc7a2891d17f923de77d895716ae03840328e331d32208c029898d012e1c2c406875305ee2d6c101821511ed2d6e77d80e100ca38cc74c882300a6263404b870910161bc4004800516b60fa403048f791ee3bec4ab8b5705ee03840328e331d32208c029898d012e1c2440586f100122e2e52583e916b7014c0e181cf0eba2f6a525c0e100ca38cc74c882300a63bec4c680970e162034393870910161bc400481c300c2000c015802f01f22eac7478b3c92bb014c4ae48f79df6255c5ab82f701c201947198e991046014c4c680970e1a201c3ce870b101a1ea43a98727027a050447b8a4b187a2e2462e8c4f06da02cc2fe80f9040e10b40868215088201d40428b509497014c50786c31882314c5c683e306da13541e248f7828204f477d895716ae0bdc07080651c663a644118053131a025c385880d0e4e1b7447b8029009e0144025890d141e1b0c6298b8d17ba0dbc059816f003124365c48b6d16a202cc08980f891ef050409e8efb12ae2d5c17b80e100ca38cc74c882300a6263404b870b101a1ea43a9872711ee)) (q (ReplayFast.packedGroup 6 0x110404049578d561aa435682f70e32286c50a8a8b0d863daa400cbc5186e38ec17b821501fe004c10143378d562fec6028c0901ef1b0c46740f38aaa002407080651c663a6402986ab0d5203cc09e813f02821c7c37a862711ea025c38787fb0f0e3bec07b8a8b040e0ccc17b8755189e1b0c19b81cb1e751d5617b86a90d5a2002199cb890a122e12103cc5d0a121dc207bce330c4e0bdc6258c4717061b0c19b82a70396307a079c55500ca1aac3548333029a052c07986f501ee1d541588a8b0e0a264c17b893b0776081a49dcb8d08f22e121ddc05307750ac60a5814d0aaa03840328e331d32014c5dc8b83056202cc74447559c662ffc38288f08deb1bd4125824d185a1c1461b46f59c662fec5ff8705131903de0798333029605342aa80e100ca38cc74c80530d561aa404b870b101a1c9c3a982b115161c1431680f701f2004c05982091d362e3207bc33301e618b438688070e3a1c244058735029a14c435580f705ee267c5da462d8e1a201c38e870910161cd40a680651c662fec51b8bae85632e0c5ff8c2d01662772079c33302960ac477d80f3040f18b45e240f380ca38cc2aa88f1012a03cc07a810d0012038474c8053021e0444103847308f231145c28b69169a310c46c8e3917aa0854017816f04061d5440386e10dea1c7400c805f181e0da41ee841f89a60f4a103c111012a03cc07a86a90d5a1dc471d8b5308da109c20f8215045631644fd820717ba3a1c3aa891d900e1b82478ce9708f23022158c333029605340328e3311e20ac44c68b3c85630ccc0a6814b11e203d40868555001203840328e331d32014c35586a9012e1c24385870d1016203440386f10e6a1c9c3a987a90e3a243438c8a8b123a2f141588bbb0dbe17f42168207088201d410a80851675247607980f5021a052c0a6800901c201947198e9900a61aac0878111123a303c4ba84d30546153c2a8815d1276255c2fe834b185d255e07080651c663a64029820905220014737805e92770d2c61b491d96aa2cdc46c8c188e3304345dc810f02222d9c5a588d91c721c645e9490d81c201947198e9900a6025c38688070e3a1c2440587350aaa00245fd8e97175e2de46048a4711ef23647aa48f1821a155400480e100ca38cc74c870517722e0c5ff8c2d0222092c411cb4b11b23a2c5e943338aaa03840328e331d32014c356862711ea0ccc0a78efb0402093404b87090e1a202c40387350e3a208c4788b8912ba2efa478c82300ca38cc2aa862701c20ccc0a78efb0402093447a8e990d561aa428488f115162eec72e8b8491e3155407080651c663a645dc8e5d1705208e07080651c663a642aa88f500a6189c199814f1df6080412680970e1620343a986ab0d52043407a882311e2311a411c0f5021a03840328e331d3200242aa88f500a6189c199814f1df6080412680970e1a201c38e879d0e1620343a986ab0d5214244118a8b17762e14087811116d22d3446c8e39042a2f42411c50901e603d435886ad17722e0c6218c0f02223114299853b090215a450e433380ca155447a8e330c4e038474c80530d561aa40a4871f05ee092c04b88230e16203439387531df603e40098203041208541998c4718ba2a2c7b5433381c201947198e9900a6025c38787fb0f0e155400485090ee21b0c199834104d123d635586a91df63d346238f7111e9208e08680651c66155431381490e3e092c17b80e11d32014c35586a9012e1c2c40687531df6208c6238c5d11e32efc545810f0222313c5b68b510bfa38e410a820690471c7c17b85090ee21b0c35688888ee31aac3548e348e3f1aac3548c2d18662a2c2848c2e8c4f3a5c2848c048aab03840328e331d32014c77d88230aaa2ea45ca8957049a025a2aac5551df6019471986ab0d521ab448687710c4e285438f814d17f630dc48e88738bfa30ba38fc6ab121a1dc435486ad0c4e285450d88f11df603840a782010c4a285a313c90d0ee223c42aa80530c4e1c7c0a682b107762dfa38fc90d11e2208c77d80e100ca38cc74c8053029e08044398097049a1c7c0598b7890e7189c4868873016624ea313c90d11e2208c77d80f30c4e053438f88f6921b23c42aa8efb0772019471986ab0cd21aa43398151027e05041e48bfb186e24745bf84e509aa30bc2fe850915591dc63b888f10aaa208c77d80e100ca38cc74c805316b62e0404b8b4907721aac33486a90ce613940a7890d04012e06478855501c201947198e9900a61c24385880b101a1bc439a872701f6000c0598b7f16e605345c4815700be15442a983dd094a2e1a5adc77111e215544118efb01c201947198e9900a603dc43980970e3e2d260a68b3d97f6093461b471f80ca38cc07080530d561aa40a78201049a2de460284d50a12303c600871f087e1fec1b483770f3e0f141f18bfc90e7155435587090e1a202c40387350e3a21cc298814d0562267e4288e5f181d21ce38688070e3a1c24405873511e2155407080530d5a053c439893b12bb055473c8974927723c435586a9171214245c2843f12760ddc5c048f18aaa208c77d80e100ca38cc74c805301be05244288bfb186e093404b870b101a1ea448e88f1185d247607080651c663a6441180530aaa3bec61b8bfb049a025c35586a9087e24ec1bb8c2a8ee3155477d83b901c201947198e9900a6) (ReplayFast.packedGroup 6 0x2f82217c0b3055e0d5a211c633144d10862d08a20877718ac513437197e2317433886690d521ab462385cb0693169c510406584a6025c384880b00c90cde1008c36856300ac03d42ad98a619c433486ad0b963be451240fd8d520382032c75b00c903ce3d8849281c33c1431a40658692098a004c6a901c2002404c80a500ca2ce45d18e4b0c922d5a032c009014a026435586a90d5a03f409f814101e631141568efb066e01946198c4f18ba0bdc35e4065866e0ab40048099014a03cc62280fd027e1aac35486ad06e2285450d80650d8621ca032c2ad0d5a1aac1b88a1b0012029477d80fd18b2019450685370ace2842032c0e100ca38cc74c82ad01fa04f409f83371df60ac439488070e3a2e34059805309a603921b8c0fd027e002405280f3066e0bdc618848518590cde0328009014a03cc77d82ad01fa050409f8e330d562fec5ff8c051812300c361833707fa298c1e983d906ea16cc5fe83ef180d0cde03280091df638cc60480fd027e2fec0a08c050d8604f45bc80b3055a023402984d30a8a1f44403871d01c90ab607980fd001202640528c45055a31342428c42855b03cc07e81410a12311c00480a50282121462a41fb8ace1292079c0fd028204fc09e8009014a02640328e330d5619a435486ad0ce60ee42728efb01e607ec15682f7142a283450d82f30bfa1b0c19b837117110bce62e84d517190ab633986690772139435586a918662dfc61b8c31168e13547258873155907ee3398669077213943558bfb16f2301460484d50d862ac2079cefb0ce603f40a08669027a0ee4272813f0012029404c80a300ca38cc0fd82ad05e60bdc1b883370a1203cc60b437187760dc45a88e4b18a90dc6356837087772d4c7258c58866f314c62786c3141d03ce0328e330012026405280fd028207ec09f82f305ee04f415680b31df6022c0708e9906de142462e85fd01e6070c5ec42f3986630c45a3850910690ab61998b371c962e1a0fdcc051682300c2848e4b180103f600480a50132028c05080651c66198c35586710cd21abc3548bb1175e2cec5de8e4b17763bec5e285fd03f62ee407e831d1cfe0f2428483fd14c2070c0e78bc30d4e165c56c85df159503f600480a101322cec0528bbd1c962eec0328e33175e3bec5e285fd0d561aa43568bb501fa0bdc1b68a15176e108c22c89fa83f700240508099167602945de8e4b177601947198baf1df62f142fe86ab0cd21aa433983b906de03f418e8149029a0f245b984e50a123a8207ec0090142026459d80a5177a392c5dd80651c662ebc77d8bc50bfa028c5d8808b01c23a645da81fb05ee2efc0a58b73016603cc0e18baa81e7014c017816f11920822004c06501c21aac354855500122e7c545870516ad00262aa800901c201947198e9900a603cc07e813d027e050437a88f5012e1c2c387880d0ff61c9c3a987a90f0e1f4c17987050d521aac1798a8b066e0ac431480b301fe0bdc61982ad185d0ac65c682b1186d0cde3558bfb16f2301460486c30a861b5c19a8a3906ba3d8a179cb8317fe30b4158c0b305ee03fa07ec0f30aaa03840328e331d32014c35586a90d5a0bcc0a6814b0dea3bec19b82b11516108407e8727101a1c2c04b893b13260bdc50d8a15077618dc5e240fd81f603f405982f716fd10860328555029a1bd40708e331d32014c478862d012d0cde77d82f302960534079855501c201947198e9900a61aac35486ad021a0cdc2178639151624ec4c980b305ee286c50a80ff0c6e1ca45e28771100e044423684210dc21c745a9897518b227dc7438f568c73312c5dc896f08e60444622442f821a0cdc77d80650aaa0bcc0a686f5029603cc00480e11c663a6402986ab0d52025c384870b1016203437887270ea61ea4400842f151618a405980ff05ee2ed46178e6f15f6001c02f462996fe2e1436f8afa885f30b417b8718866f3bec032855505e6053437a814b1c6623c448642f381e6155407080651c663a6402986ad1df60bcc37a8149040209345d78b791d520cdc07d87290e4e201c406871d0e6e257219bc0651c660bcc77d85550dea08041268baf00123a5c47a80f301c23a6402986ab021a27440888b4111b2011c5e48081005e110402e86f110161e9c21786290c722b72179cefb00ca00242aa88f501e603847198e9900a61aac35480970e16203439387a9066e052410082f301f600540598b8316f22a2c3ae42f381c201947198e9900a6025c385880d0f5203cc00486ab0d5223dc4118a8b05e60054059875d95f62e12179c6a90d56208c545800911ee03840328e331d32014c04b870d100e1c74385880d0f521c2440586f101e61d745b98bbb15f6039426982f28ebb1aa43558a8b021a03840328e331d32014c04b870d100e1c74385880d0f521c2440586f101e60024088875d181e134c1798afb169a23647458bd485e7014c1b4800705e60f4a411c10d0aaa002407080651c663a645dc8b830222208a47bc10d01c201947198e99175e2de408888f716810cde385880d0f521d4c3938e990d561aa419b80fd01f600544ab82f7185a30dc5458afb185d255e38787fb0fa61c2c40687a917f62ffc74b8baf180a302421586c30882150c2a8855318060ff424f43378d561aa408683371002255c6168bb51516043c0888c2f16c62d1c2fe8047085e))) (q (q (ReplayFast.packedGroup 6 0xf621e4c5fd1e590eee36f86710cd21aa435681e70b860f2417b83bb0ce219a42e186af0d621ab45fa8b8d18be0abc4d182b5134e11842eb83fb13350f266048bdf0792168c60342f38cea19a410382cd1df60ab41dc86710d521ab40a782f303ee2bcc78a820f0426085401286270c5a1af60f385c31c0918b600486ab16322c445988e0b16560abc5304627877201b43388669137a079c2e1862c85e70bcc17b8a270fa10bce6048bdf16f20abc53142079df60ab41dc86a90d5a04f40a582f30c4e100476e8069003a00fc10986ab0d5a1d8c17b82070d7a23244848a231789081e35486ad0a12081c5df8b510bfa044448547d18d561aa435689a5134217f4103476398122d045d788011809189e00486b30d622cc47058b2b162a232458d8f15026a10864008b0c85e7052c09e8efb055a0ee435986b10d5e189c36d82f31e2a119c09a81e306c2285c21042f385e6289428488c914251b6e33a86691441189e358856900121aac5988e0b16562ca458a86c30aa62b22210c1ad056a03d447c43c9828201b46018baf17be2de423680a906e3015c15788348693384c23042f38d6215a435586ad18062ebc3138c050aa6270c564832d14210ad635586a90d5a26944d0842513390ab60368ecb1df625bc12f82ad185e2f9c19b8c2d0e2a0dbc2d382b516fe02cc17985fd17f61e745798bcf006a006436e880d0e161e6c04b8ead01360f22179c2b516fe19d433482cd17ce3bec19b8c2d0b4e002459086710b961aa451b42b597ce3bec19b8c2d0b4e19a433885cb0d661ac435580df027a21445da850912ba17f45fd879d1e2a044409a8918855b19a477d86710b9619d435482f317da314c77c82b51df6314c77c86690ce2172c35986b10d5604f40a58c4f0d860ab456a82f701ea300448f8f1502690bce77d825f0cd219c42e5896f1d9601b435986b10cea1aa435688fb059a0bcc0a08371069207dc5798f15041e084c09a821502d6108436d8beb16ee2eb43e88bc706de02cc08880350136006448e80768db70abc5c18b73166e169c04d8634884300243b1842117d62c642d081e717e510863b1842103ce1b6a3b1c6ab0d5a268c4e380f511fd10860048b25161a2c542d3811111fd0d2633486710b961aa435686df120a079c1a48beb17be2fcc17b85fd08410dc633486710b96002435986b10d561ab45988bf5171a312c0f382af18be16944d189c71e3603d478a813511fd0bce33a866911f60b3477d86a90d5a0dc447a876303ce0bcc10748fb8cd23bec33885cb0d6619d409e814b11ea079c0f182c506c206b42848bf1184a0a9447d42b5859a2e1415782b513a50d26157834905ee2de2482c6a90d5a274431cc2f70c711b7e0048b1b05ee1b7a3b1c763180918b635786b108ce2b4c3168905155a0abc4788bef0c9e2fca482c90513b218cc31189de8c5b2fd415786ab18b218b41038445137526f60048b3108f22c6402b8aca920b1aac35489c713a610944de42f385e62ab456c42f38cd219c42e586ab05e62fd45f58bf117e614242d089c685e719cc33484e50d5623ec4e389c10db60bcc62548fb8a12317436d8a4691f31ab448288f9064623ea47ac6690ce2172c00486ab16322cc45928e0b11ea2caa56cc2670359247648e870095a71abc35884670d561ab41998b87166e11144fb8a83065a26ea565c00916322ca458b8b0d049e00d4222809f15633b8c03d4a27955a1af40d688c906ba289a556c50906660abc5f84a37946e274a1a4c6a90d5a0abc5c18b8d13ba0d2236fc0090d521ab458c8b110dbe2cc21b8c3711219298e3558c050c4e298636189cc93a33024338866917fe172c4e88a478d7e275a51bc2a903c63072514cb77054a2df250ec467143a1182486c6750cd20b3400486ab0d5a2c645888b211c162432511c11116a5284e62e86b114450dc617b86a90d5a284c2fe8a290d860dc2509c6690ce2172c6258c5d0a12079c5094a238ad2288c62c43bb8bfa0eea513cbf5054a30a2512c75518b9288e35586ad05ee232450885531789284e35586ad05ee23245098bf50b4a317a155c2ab0f0928860f182c4943b00fc7094a1b8c9e27523b1cc090ce219a45ff85cb13a21d8a4cfc99f049609245f3499f933e2fea50bc2a3001206b470581e30c8a14245f882a5184919165f682a518410bf617e8644942b014c71e4a0f88ea1c146164a0d8caa124a4eec9dd171927ee6098bf70bfa306a37fcefd0dfe2fda4eec5fd16f1274660485a717bd267e1278bde931b39a4378495d97ce0cdc35586710cd21aa42e58c2d0b4e2b420f7c219126106b60f781ac92af0d1c0d6493b8ca22b72494c5c315a9243617b82af134123de35586550d862b7247ac6c30b4e2b52478c6ab0d522b7456b863315a5232635586ad05ee1b0c50d46bd8d561aa43568c47180a317454582f70d7a313a439c92902b920d67528096904709247214801822226d23e9c79b0f5320343d4406180a6025c384880b0de2018400286348fa32f7c78a8b3e8f3b2d1c78a8bfa8ee3025c75380e48ebb025c384870d1016201c378879d00be001c1e247198d561aa421f46f58d521ab4514862b0dc10eee37083bb14511b863568edf14451b7e15786398bfa2692316cc091e2a2d4a314c3ed092115561a389e2885f01b4217454582d618d2242c245049e) (ReplayFast.packedGroup 6 0x19442d18a430dc20c8c58043bb8cea19a41dd429180122c6c70588c91655080e60b82030a120a4435e44078cea19a462e83bb8a1206b409e82cc82e33bec10380090d6619c4334835f02e22c9c5f68c1318a6313c36181e905cb170c62886510b462c020b8c2070d660d7c0328efb001219c4334817107760b9458c8bf103d2170c20342e587760a4433886690c5a07a417285c3080e316c32885a3147e1b82316c2e5027a18b231cc21d013a3902203c6ab0d52142436188f115b610063118ad48777002433186ab0ce219a43578b3117ea31740ee850903d20b942e1859718be0d2c157813d17190d2e4e389cb0b9e2712148c0090d521ab458e8c1b182e077428486c30522007401f896104210a460048b1d18362f8435586710cd201a40f48407125105c610386b306be019477d86750cd21abc09e8161059a05c431681dd046e3b82101c009163a2f845fb84010405019677d8207090a01b435986750cd21aa4356836300ca2fb46098c531776015c1a380a70ea6313c0a582cd170a1d9c157899913720bdc31b862518021cb413040658d66081c1b18efb0cea19a435486ad00ca052c16681ad0c72083c36d834b175a2f145b982af08420a44212870f077626a21a5c2150cea19a416681ad090a01b41a58347014e1d9c21387630e3e2ddc02a865304c11d8e5fa871f80ae39021a5c6750cd20b345f08c1b1e620d2c210470f835a03d419188f900fa26fa31cc6750cd20b343598363090a1aa435680f70e1e2eb45d78bc516e60abc31c470f835a01b41a380a70ece109c4ee8055012e1c3c3fd87870ec617f438f8bde8ec72fd460482af106d03de35486ad13f637ec7964065840e3bec0328c1b01ee305a3abc5fd18b91d4e0048b271776314c03686ab0d5a3d3436180971472279c38480f51016244439a8edb02b6154c70a8c4c8e4f18944f2471f855e108635f89b880cb1acc10383631df6108438f872700ca2fd407b8bf08e4f1aac5e28bbf0a121b0c35e81e912762f0a032c03f0d660d8c39380a70d660d8c07b83470ea63bb423c805700da315432a80648ea719c433485cb188e169c35f8a448e4f029c02b848500da31747a68509012e1af44ab870d0546201c3a481dd036205b45ee471f80121aac5988b151c162cac1a386c31471108635983630d6204d438f86b30d6204d421083630cea19a45e28bbf0a1226d435e81ad1e020b3402080b505c6035238fc3470e3e03dc5a881110d7e244238fc6ab18ba2d4c2848111121d10860048b31162a108459541b380ae06ca36dc6b30d5e1aa43568e6d041d03de355850901ed155632b8c5e85e7002435486ad16622c6c58a85fd05ee15520b8c2070db605c4486840105e51b6e35986af047619d433482cd00121aac58d8bf717be30145bc8509055e1af449281dd18ad07be0f78068877302ac238809683df19c433486a9077105c617b8207090a01b435986ab0d5e1aa4356823b03de1b6c10c809d1262206c4998509084e2fc404b81710ead07be00486ab0d5a382c0f78b0c88030bdc355814100121acc35786ad163a305c28486bd03ba08dc5e58931043639445a143b98802105c1dc470b8e1e025a1dcc5c70c85080e02b848505e60ee417b81710e16315423682028e170bcc01f86b30d621abc28486bd03ba08dc1a4c3490105080e0368c170156025c385880d0e4e1d4c10182151dc23a540868b6d016203e21dcc03f090a01b435986af17ee301460180ab08ee142404b86bd0e1207744058069046e1ec40f483dd0106301c220865709250bce35986b10d561abc356823b08ce0bcc17b86db0772305462a82190a1224c236dc6b30d5e08ec35586ad16862d44284893118ae077435ec6b30cea19a4162835f03590ee635586ad088a24bc4fb82190a12305a179c6b30d5e08ec35586750cd21ab45fb8b41180a300c2848445128627dc5418c57065a077416289ba855b13b4034420780121aa4356820717362e845898b9300e2015c1278efb168a2ea45798f15041e084c23c8b911672085400e8035055a2ac404f8e1517450ab60048b130882111c2228b9d174610342504207801219c433486a90d5a01b4156820716422f9c02b87151df6097c19b899307722fec3ce8213004a079c2e18c351c0a168c1798c308773081c77d833717ce30bc0048b21055a19d433886690d5217f41dc82cd16fe079c2e18c3503c6168c7878c1c87730cdc5f3800916420ee435586710cd21aa40a5871f03ce170c61a85a315a10bce04f8634840f0ab400486750ce219a435486ad1df6081c5938bed18a60bcc1668b85055e1af46008213004a079c2e18c511c0a168c50d8c4c8d7b314c35486ad05ee26a44d283bb8c4a269a179cefb040e314c0048b270d661ac409e814b0db62eec62786c305e60bdc6008f15169a04d40f181110c8a0d8447c42f380122c9c35689a903c61912103cefb04be0ab435986b10cea19c433486a90d5a081c16682f302820eec5798f15042604d401287630d7a01b400486ab0d522c645888b31162a2c5c5868057055e11e401a811101362404772842511f91d8e35686a90776084c012820f042a3c5457986691df60ab40368671137a079c2e186df880a0f52313cc5916a6317c2228a8687770bcc33a8669040e0b3477d825f055a19c436f83bb0802079c2e183fb89b2)) (q (ReplayFast.packedGroup 6 0xd44057834886e72f7c5d78c091806301c15780a90b4620d21a4c0fd00e227741dd80970e1a201c38e80e3055e2f7c2fe8bf485fb01940a186750cd20b3407b81e705e5081e359836100ca03bc0a186750cd20b340ac86ad133e081c5dd8c011842191415ac34505f9081e0d6814301fa03bc0ac86b10d5e01c42138425056a0d24148820708ce3c741dc8e430e9a1f541b943b985222eb45ae8be5178e383c1a28e9286e71c44390809701c602bc5ac80a916d50d263568b7716e62df41a282a505fb26640fe892285e71aa417e42b58ce2198c35785970cd21a9c07e8bdf175e2de46018bf91792301c15780a9068a05b431a89b70ba226ca0b8c42502e2081c148c2a7055e2f92103c2b5135905c65bb8b7316fa0d1415289ac81fb015402b8b7681ef03bc0ac814300121aac58c8b27162a2c4402b824f00e20abc77d8b3108f217f458d8e4f15e63c5410a8b17161a026c01a8ab1084a051c4e686c3165501960328e3301ee3bec5a240f780ca38cc07b8c2f17f60bcc004817081ef03dc0328e330d66198c33486af01fa0d2417b829103aa07440e386a706be08dc1b98141040d0dce3568c1318420ee45ea42078cea1acc331829905ee1aac3568373079214244988207080f085c5e643c98d5a30945ec83b98686085c4964373982e302c2848206852303dc0328e331df60024598814105210d260328e3301fa1bfc07b8e9900121acc33186750ce21abc58d8bf7180207540e881c7180e165c1af8bf9046e2f2414c8343069200fc74a8b5f051e25e42c48e1317f90d263558b4118ae027439e8937103a109c72042078d561ab44f08a1905ae25da07bc0651c66081c07b8c2f17f60bce77d83370bfa0cdc7198bfb181a002459086b30d5e1aa40ea81c7186a2f3c11b8651042e259a07bc6b3040e0d8c0328e330d521ab407b8c13177630041a382f713ce278c77d872718a50b960e3823681ef019410386b306c60bcc07b84150d660194103836305e63bec17282f7077201a2172c6b306c638cc37f8e9917ee30245d78479014e0d1c0ea81c7180e1944419837281ef3bec03282070d660d8c1798e330dfe1abc21182f7077207540e881c7046e0d241dd82e501ed0eee236847918b10b9635886af010639f423040f780ca38cc10386b306c63bec21182f70d621aac35786a90d5a119c07b882b105a109441440f78d661abc0328e33040e0d8c17981c7046e198c0e8866903aa1a9c77d842305ee1bfc74c8545079206fc07b83bb0aaa0b921a4c6b30cc61abc11b86690d4e0ee474c867112de170420385450d621abc1a445458ce2198c35785970d62119c31383c90bfa1bd2211cbf718122ebc60183470caa1afc52743c9879210845d8809d16751086053809b1685101e3568059104a3aac60843c9812e1c2440586fd07922ec45e58b43022200d410d80768793315c71f43b98d621aac35786a90d5a010401f8edb008a3c0423489091216109448342f39c66002458e8efb05e5081e032800902e203f6032800901fa3bec03281cd040d0d467268bc4840f38cc0048b310eaa2c6a0f7c1ef177a027c59d41ef8152026c5a74171839a2c8207ec1cd164d0196203814100c903862d1863480cb101c0328b93174201c41038b9b172e19d43348ba501c22ea436180fd02e207bc1628b9906860f220f7cba9172e002458986630ce21abc0ee8421069e2e445d38597173a19442c48af681fb2ea43618ba1172e002458981590d621abc5d188f70caa109450e8a9481c32e945cb8b93173619d433480e102e203f41628b990d7a0d0c15289b90a6a159c4d840fd97262e5c5d2835100122c4c24281dd172203f404e8b39007e07ba07ec16d01f905c65c98b97174a0d445cd80091626015c24286b306820d7c0ee8b910c72394459c40e1974a0d445cd8b9300ae12145cb800916261aa45d180ab07721c34403874902e207745c8816d01c105c65c981711735108600481e91625101e0328b9300ae2e840388207173612145cb81590d521ab45c78347014e3bec5a28ba908f2025c384880b0eb639047b082150c461514108417197320a943894065840e0194617817102823bec0048b21181a2f9c35986630d5619d46198509080e108c60e8421082e078477f8bcf05322d8c147885c81fb015c07e44219866090c02b806d18620ee438688070e9204f45bf82a90e2a06c21a7c0451c0505c60328be7040e3034121805700122c8403686b306c62ed40538efb066e264c04b870910161d6c210834f084630741a682630caa30c420b8170884700240f48b20869f0cdc60686710cd2170c61a8651069e290a210cbb500da30340538be700ae090c4c980970e12202c3ad83370d660d8c617800916421aac3548c330a12101c0f081e9179e30740b6834d0c6a098c3118a34880f0cdc60686710cd2170c61a865111e105c678f84a480cb01940a0817087930a944dc42b5856a0c8c4df43bb8d521ab417b83c885cb1ab46018b4f18460bdc10c83431259080e35486ad04060cb421186e08407275431989d882e33bec10380090cea19a40b88203164e304c6298c4f0d860b940f482c5184219141a189b885cb314c6098bed0ce219a4172420382e2019477d8207001219d4334840704060eec5958bf10c5a07a41628c2506860a94210462d97e219c433485c318b6) (q (ReplayFast.packedGroup 6 0x1a1414e429f8d0a0a7a213c6a90c150c163568304884b1aac28a44238d52183a210c6ab0a2d101e355851288031a042ca43c98d0216721ddc6810b310ee6340859a86e71a0c26843558d5218321a8c6a90c210d26354860885371a1414d42a18d0a0a8214cc68505310cde33f86a686071ab418143338d561462032c41d00c905e6342817885fb0df41e942f3808a384a172c00916610b360048b28856f002459342b580122c92155c00916450a5e0048b1e8523002458e425f80122cba118c2310d7508163a8820484b3292402e423d80da02c408780f88477160401342378c2a1aea098c7fd0eb104be09886b9025d086618b861d046d081e1038111021e33d2103cd11022634ca101c245014e0d1c12e42018c3a11820efc057055e25d20eec3dd03f506b675b81598faa1e22070c24f00ae0aac41b40978d720d7a044c2a91e9d019601c814500721ab4032833f012e00e403281490f7a1aac33886690d52022407089c915b603f40f3864915ae170c0d6820081fb00245888b1f05522c62070c08902b200e4032814901fa05343de83330a122fc46128c0504920aa47248974811300e40a686a9011207743248b44811300e404486ab0ce219a435480e083bb142477d820281c3079c32480e080cb00e433a866900ca3c220d6c62b15a105c63c587ae81c3170c10088f10c4a100204bc2671c9d01960f1806500720d540a680090d561aa4705809680cb019401c814d027e01c40708af31e2a393c10a81e300122c4c58a8e0b162e2c3405980350222026c03b80fb0dfa03de405872481c3078c044c009040d019601c8355029a0adc35586a916e20ccc0448065012f1e3451a408980720adc1aa814d16e20ccc09f8b730d661ac43558f15026a2cdc088890f0d96246a032cefb13b900e600486b30cea19a435786ad00ca03bc0a180e101120d7c163815900722c9c6178c1318422e1479d8343133203dc7198c0103fa0b9404b40f780ca00e407b813b177503de01c80e1182602245f686b306be19d4334806502860b1c5c28f3b185e30841a189b90d5a26644108055048a03bc0ac80a701ee300472782151d5e18dc77d8c5281ef390c0fe8e268073019409d8038812f1ab44918921064624aa01cc07100ca03bc33a866902860224163815901c21acc1af8219007214f45da8c1d181a015404b8be71c66071c37f8bfb179e17f410b8337141e3aba04bc34d01de14f402a807102b21aac35682a9048626bc4cc84271d5e08540fe8e4f17f500e603280e10112086403880ef0cea19a40a182c702b21acc1af86af035a109c21280391c66071c37f823701ee05c404b8bb317562ebc1a182a7042e248a04bc0550dfe03bc33a866902860b1c0ac86b306be097c78e809682e31ab45d88c0b17ee0a9c15a409780aa029c1a380971c820a9c2038f6281ef01c40a18b7316f608f41a3823a8073019407786750cd2050c04482c702b20384359835f035a109c10c80710d521ab407e80f7090a05c401c814703ba096414881df1cd6025a0efcbad16b23d440578f20812f1ab405383471c82025c4cc870d03fa201c5af871d03bd0a4603286b10d5e3c74233834f08d109665d88c0b182e0d1436089b883bb050c5b98b7b014e2212044c06502760194070808900122c9c0e88bed03ba2f540b68c2f090a050c5c28055055e06c43a2880b0eb619d433482cd182603bc0ac86b30d5a0d8c5dd80a7068e266412e81fd042a2f5a044c21903a207a40ee813b028603f403886a900722f9c5da8c0d186a2f3c12180a702da051c61980890c6a167c2d1864d066d00e63598363028603f433a8669059a086403880ef02b212140d684270852109411e825917622eb45d582af052e3d443a687d50e221ba404b809d139e02bc01c4259890a050c07e825f1e3a09640538347012e3904384821510163b8439a810d02a9097e21086db04be0d1c62b8e4084bf2d0c5e58bf7043600d4558425981fa2f845b08bcb1e6205b472c81de847b050c5b98b7b16ea029c1a38e41042a085c7278b78843301c407781590286002435986750cd22c8458e8b110276091402a836304b22c5410c83471c9e38cc10a82cd1c82109c4ab423b9c661aa402c882f17061c144ee421980e2050c0048b1d04b22c4458a8055068e086458780af028e2cac23b80970e121c3440588070e6a1c740ae80e301ca0a8c29981ac8433002458d8b1d0d661abc78e8b0d047608640a3893d0d822caa0efc0af01c5038603280ef01c2077c0e680e11c660024593820796363bec2fe8b3084071d5c602403980720062070c0650276038207bc29114510386032814301fa03bc0ac800901ee2c846178be7176a01c40ec81e7179e30d40b6820303ee1e7404d82f304be0cdc4c980e084072fec2fe8efb066d07be36a815c81ef019407781430cea19a416681590d6619c435486ad01ee0bf412f835103c6079c1b085c3040e3c54109816b028e385407e86b10d5e119c0f7817117da2eec6298c210c8a2d346278203068a01ac793833482e305c40d6420780ca050c33a8669059a03dc0f181e705fa076410380f706a23852103c6b304be0194077814302b21abc103823d1e3a0d245dd8c2117aa2e143228b69068a02bc749435180821acc35886ab0d5a2182101c62504050d2607e807113ba0eec1b985fd16de) (ReplayFast.packedGroup 6 0x25de30d86ba8f5b0dac3d640e98372395c07449758d320cda4b7c3191bf1179e29086ba832705b43cd87a10a8a254c2ce8193036a0b4c2f349678dee1e7c1f383c5000e017a4b0c6050c0e17024aec2430c691b7636e81b2861b084c1068281061a0c124abc16d12a309440d94943807e01a23d5c7950f5524f6228893b86ee10e249bc0b1022603ea499c34304c524c605980e8925f0154347492d8a222a3a1dac04f099a0ed2386c0b3021e1c32495c163123d0c0e184830292531ab418486ba924b0e34490c56d0b15247e2938568923b12d420383b709c90e9e35b86b5026a04cc0238082873f0e7c1d38026923736fc65983e31b8524666488d9107c6364a2f6c6950bda0cda488c19d03551e363c6805e921f0c4414c490d921a34142218d00921b11142238d6692171a5419b49099b6e35841548d9e920f17dc19b477f8c6e130229ec6370a791dae313876a8c5b18b43bf49058c4e162a3eac4750fa920163428804920305741bdc37b0e710ac6015805f131e0ac247fcf3f1ca6038a3e9c04b010506060c081830cf910c6041831b01010f3623a836f079a1f4c218476786ea1d9a47ec0b30ee123ee21d843f0a3e037247cc07108ee198a47bc24f1da923d6112808291e3088c464c17504152216021806890c3177c2ed8a7090bb17542ec85d114d5214636686c514f520e641c88510d8e1b2c526485196161b5452848398d9a1b143688a4e8f3b1e741e2483786a2185421c48358056111403c48338a1210aa417c5bd038103e605980f8905b0dec380482b95162a3c414c615084d209e051805c904b02bc0598ce08a2b1454379477180aa1dc2411c051004d208623e85a1078d207632a82629037139c27683ae845f08bc041430386720a0418147db894e130a308c6110fb51ffe2b587fe81bb12d421240d981ba006c06c43b786fa0f521d6c3ad003e0eda408c04b08a20ddc1d7480d8cd610a216ac2d50fba162c32c84c0901712bc1b948098d3a1392403c31103460a82402c3110d75200613c829c8ffb0c4414d47fb8aea0d223fbc16706c1041e290810708491fd62bc8577004d1fbe18686ba85ff0bfc54687308fdb15d421447eb84de0bfa3f3c26706bd1f8602b87a11da2254c76a800f03651f7e28f84208fb30dd479e47d7809602023eac36f07d21e9a3e8ce910df91f1e1228347065d1f0e01880a307de017a3dec57b06911ee612283470d1e056419747af8a4e04e23d6c03107c61e9e1e3879d931a017a3a0c03f010118f632785a10c791a0e15380e280ef01dc3a081568acb12d428d8547080d0d6e1ad8e95024a011c117822d045605a43a686830ac91e5e017805e8477160c11d4787804602e405d83db06bb16d42dc867c86b70d6c1ae8e95024a011c117822b01021d3429486830f0d1e4e35d822f04d10e061c0837f0cf91e3e037824b0f59166618c82988a33166428c478d92a206ca3c5c2af03be395c0d847898ace12723c3c35b0d751de620a84a48dff08bc37f477782da1b8c4a881b087970f2c0da477584f20a623b7c40500d118ee31d83348ecf0fe41ea476386ea137c1e9475980560fb4224805f0eaf263c03c47559d22398a070c2a501c11d4e04c802b00b91d4628380fe84130bdc12580f71db21d4400982088ea30bdc07c474d81ae037405c82988e93192c324857b08451d161b583c48e87055c03c87419dee1cda12cc02b0222096239ec2a909090f2e76783ca8e771a9c38044d19892055a11cc23909a11cce2cb874a8e5b112403c47278dae0552392cc2702a9145e0728e1d0a2d1c7e26c83d28e3b0dd41d747178cfe1aea38ac4d501d11c4e3318e6281e7198c07947118192065c013470f8ab61292386c0e51e5e03ea384c5a50e0b0dac1e346ff88ba020a11cc74b0b2e0b6211ac2d710c506ae11c86b7046902f601080bd053606aa37ac2a90ddb134472b84848dd73a4424246e198723a721bdcc3900b90de61ba83b2840b01bc10b816f040904a6729805c824f049c09486ba85970dec1bc867c84630124119845f010508761198230813b01747298484806b027401a821d0dc10b0e161866f05951ba60db86e59d9e0f1a102c24104091b860358eb08c7301ac31c463580ae18d236ec0590dd518a605286288db711c441346d9848a3d82217c24f085d1b060588e70856301ac15840098012382a02ec05300b9018e029806280bf014c02f40f980da03e20d8c057036101ee035807a81f701b407d40ff80da03fa1e3c059078d01de0358076885b01c421643c580b20f121e6c05907990f2e02c83ca836b015c0da41b980ae06e20dbc057036d03a602a80e881cb015407240e780aa039a215c071085501e60358078841301bc104443180e210c235fc8090f8d1af640487de8d67201c3f546af900e1dd2353c8070e2d198e40588388a27202c289465f90161fda329c80b0f4d19363c7876e8c8b1e3c39946378fb21f0a316c7fd0fe9189e3fe87e08c2320443f3460f8f161fba306c78b0fad182e3c587b88c131e2c3cb459d8faa1fb22cdc7d50ef116663ea87428b2f1fec3bb45958ff61cea28ac80d0a29155640687928a8b20343a0453d900a197a00cc6ed0031146637480188a2f1b9400c45158dba0062289c6d900310966050805304b1134602b8822890b02cc071c05501c510a63408596853b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25461528a128dcb169c3728950967f0fb4018805e8f3b1d2c37b805d000a06ca001c96707ce3874607801500061e7247ec06d11f92cf60278e2b01ad2cee18b819d05312ce62008199073d2cde18b86ba9663013c1d745778aee0e8c2004b2f8cf219ac16348679ce61bca191c31502ce1eba144c32310cd06a602780da820b009c0828288833706a40cd45478a8e0372148cef5052112e634d84b895f7053418245c595f61712396c0370e592cae13d829a96530ddc0134b27815e0392592cf2b0591066e18c819a945f28bc4b84b2389aa23f2081c1030849066e0cd8b1b01920a6a590c02d00bd2c261ba8b1a945f2c240fe8a2e963f1a7425c4b1d8192009a58dc27d04fe009a142c283050926be0258f16850b0a1401348c780ae26ba45ec0d105410b5e44b88ef05ae2192444c31f111122ee45d88c70a7622f258cc8cf0a6623123aec0590eb90f3628483cc96231a645884b178a4e1c5a58ac0b9017619f2589c6170d521aea588c28505892c3e3528dba961b149c35d4b078092020a582c8b90d8e22d249fc6c7127d2c0658086d50d9623b2580c8950d8e225a57dc69b0b852bce4518af18d8e229252eca5d0d8e297a576cd6718e60f9c6b14ae786ea0f5a572c1f3110a07b2570c5d315fd2b6e3668ad98d8a23b2557c4a9094e2aba56bcaad053116a631185a894fb187c402494f94fa1b1c53c494d929e2532569c1c905912b464778acb8d8e23aa564c2ed06c12ad62e988e08eff0e342e9877e95671a6c33e857f8afa15fa558c3a106e52ab60cb81a1004d2a96493849094ab194c37e46bd8d7a2a92529c38f071a2952527c38f071a294a3f1c5dd0fc51a26527868915d52aa61788a74954f14d429b8aae917714d429b88ba954b15b42ff4a9d87020f6a260c38f09821f6e3ed858e95371b1c46a4a9583460eea4ebc3370d2e13f24a7c6c7129d261631289848d1719bc19b46898c462b8a0d2c1a5079117161e985c48d0f1a1c345868913ad0d8e2b786230bfd075e1b081d706c50a261828287850e0a2401348f3818e23cc0ab4a878d92234a541c413094929de1878101060929d62f7890a8d1b0efc3464a698a6a29a2539c65b052511ae770846a8af314ec55941998af20664214477f8efe2482538c4a70fc70e34492877f8efe1f8a536c1c103d529ae26a8cf88fdf16743d047e585020c0c19c869905ce279c162465d8fde1f8a326c69905ce0b1231bc56f0c6616a2262c7e30fca193431b82930cba13123f7c637098d1ab635687ee847f0c4c11f4a45804e03545224a698a6e2aa23f9c3130e2d1af63f986bd1241298e53186c70d8a2a8a531caa50d9a2a9a4d8c9b10d8e1b2454d49b1954a1b4c54e4997932e26c436386c515d126c64cb8aeb0d9a2bb24cbc6c90da61b3c585498b93621b243698b069313265c4c486c71315265e36486d3132d08fe133823e8fb718dc3f147bb9bde1eec3ed4a61833e0f22527c6250c662b82526c0c3109112e625c867c947b14ec55a4987818620ea330c6610d7526163118aa08d7f261c36389848b530efc2d446018d7e1fcc3004a3b94761b5436b8a4c947728f436486c7147528f652786d3147929461c68e2c85670acc36386c516090ace1598b08949b2bac3658a3a93632b9c3638ae485ff09bc17f811880ef026c03b471183421c4205ec0b501791d0e04d87428d1b1a344d84967814a259a499c24512652076055881c91ef015c47b4a49814e39da31ec47d0c791e2e127878a9433120450c49a587d22692430c5d110c11cb604f872c8eb3027c3ac46db81521b6a36cc0a70db1283e2368a0e938300cc4e0407d8a5a01f2403c2eb100d1fee30987fa948f10f421d84af148b0ddc1b94a438b4e1b7251fc4d90fb128e60b3891e8ebb1d7400080110f3928de15489b4946b19e42e34a298aea184c2144837906e109a513ce5300bd289613d830b0609288e10b82028f4f181432346dd8f4e1b72510cdc71b9e17f46d54a1d91b622ac1c788b4943717742eb85e115e128661f389c48c5718ac53a862314ed18ae315862514dd285e2e785dd0bb629ca42eca6d10ba29a2509c16d049e06c2508c4af084915fe2bf802685a721e443282d311dd283e1b68443085527ee2d683d493ef181447d49e782f608324f2c03d07d616241ca49e38c2a160421a8348904f00b441349e182e607024eec2450156195c7064411808a104403449d9803e0f4a4a8c5a712a1274e294837293a30f7c66a49cf823a0202260c4a909811d0e0198742939b158435d49cb814e1dc2386c5090e1927266e68dc50bfa36a24e3c4d501c927164e283ed07de37a24e2cddd07e2377a4e1c0a100b9270608a809b00f11ca635387288e8704543a1473b8066026c39d49bf880219dc1b944ad8a0a140c29484ad06e526f622e84a093770f7c63b49a587ca26924dcc2af1c4926de378805c8c1b15043068722936b05b40d849b18c5616a24d7c0a30486198c3b886f1000601724d6c2491dd126a603282b6934b0f8465f496f81ae1726342896e8b8b172433585c4934700ac71e49a187c636ea39dc1150e7501f630e807d08d5267e0b6895c933b0dbc215499b831e163a39dc0790e76031a4bac98f19590ba617489748f4f005c00287a6933300c402f83950aaa1bca4c9c56b0b15263e1f383ed1b7125e634c82e7066d) (ReplayFast.packedGroup 6 0x73467544ad827a337c021813f19de07440e68ced19d60a9c318404399ce010c256878d19e512b625687ee8bc7195c2be44ad99ce03a467d85a505e633c41f0836b028233e423d83c70f42254c3cf8e1d095a0abc4ec44ad836a004c38a404385e633f43b28cf101d233ec67385a3008633945d786e512ae0f741f5874f19ee183c2b385e3093e1a84256404381d233ec02188851c2a101467b85e919e51d9667880e919f6339c2d1864f0ca233dc67581d919ca255c3a787a30282159c67c8dfd08fe33cc1f0836b0ec91b966728baf101903a63728cf3027e03a467746e5977a1b925e2c01f00d12ef609f8cef03d233b40f38ceb054a04f43188cde81d307540748ce68327064c5de49d9827e33ba318c2450686276463080a30112339c75b81591d3e0cd4197825d04c60bd410a8df719d201bc75c863119fa16f432549d98686091412a82cf080a0504179888500d233e46788ce5003e27643c283350d860f5467e85ad0b7a07b24ecc4051d6639943ca80e71426134c67382fd1bfe075467a8cf719f624c61b68b528f1b04fc677813d049e04ec66f8ce1055e1e343908953103a06da3c6c93109a60d5e20281b993b201a2074c1e119ca07a467689510e963874152813b027a1e345e28ce0801f0154157800f1daa0d5c73280130371003e006800f01d12f164988cde978733b40e28ce4977f07bc36d4bb7848a198a4c6c3e9078e263474e4a6b80de092c76a4a4399ea28361fe82fc90470df46ff42cb8596208a3b2c3c70b4a1d92410caa90a0518f60f38ceb0c7a0784672463d80e211b4054836f03aa18f46738cfd02da257440ec59f0c951fe60a68a6a8fdf04f466f46e583aa339a0c9c36b0dca11bc0c983c50f1b04f466f814114d5064e2c4803d0f461bec3d0859d0dca1fbc630819319d6195c3c685e48fdf029402f478d9da211bc02c80ab0f1a04fc76a824519dd064e1798cf106d61b9423781d919ca2ebc01e81e319da064c3b2c1cd19cd17a61798cf106d633f42f4864f19d607643b244978156195c24b46e587ce0f7c5de8c608c7b1b9431e478d8b3e01c467a806f19d217a43d38cfc8ecb16846788baf07c220843f785e48daf04ec67146d1828a3382359c5a3176e0004007878c8c7b1b5c63045e98c7a207432a8247015616841f2846f0bd21ed43fc84970d9218fa2f4c6550b420f9435986d10bd118f61f2824708de1d7c3ad87651da2197c30588210c7a28341b4836f0bf6110421d8cf48daf091c05583e71486339c32a846f03923394017805f0df21bec74f860b0dae098a372c1d503c2339c67286e507be2ef61798cf0912f08ac4d748038aba13921fcc3f913f5138e14c8803009a035a270c4e109c605f2444c2891112225a5ddc9e103e90a26144887890cb219445c41038a42040a5dccbb91aa6111c67b4bb98892110c67a42b181320ac22bec4430af92ede1288060976b249c2494b45802a0f12526c2cf168a2422144c28910d12196526886497672294364889e938b0f9c1ef8cc28ddf1bbc149451580a61452373c5cd07d22712078c0f10dcd2ec60898d0c946b19bc51a4baf99ca16246784bad991e17f464f4bab8222055a5d4c4cd07651f7e25a8332897712ec3ef4ba7844a3b825d2c55302b92e8e4c68b509743113c2504b9f90c61b1c4324b9d88b21f5a59fcef700f12c660528b3e91ab175446d48bb91762c6446a4b9b8a521cca3f3c2f10fcd2e6626c82fc87070e0c287843e8fbf1f7c203c147080d067e0cf861b08512bee0a38afa8b53175c2d4415b8aa6056a5cbc053014609043854035868e091401a4b958d6a1adc09a4b7596ea1b8a479c0af11e51eae1b6842d0f560e525c9c03f01051b5e36b8496879318641e44b91816e02ec21247758a560dca171c2e30ee92e3e08a810f1a112e3636388ee9717085417a820a8dd3169412786e8971318141064a4388fa290a5c3c09900bd2e166738d2d022234ba5c1c115022635c25c0c5950ec12dfe05980e496fb1b1c4224b7b816603ea1bdc3150269057e1bd815e96f3141c49d4b778302082a5bacec704b92dce22584a096e30fd4781494f86de11d41e3485190a2253a5b7c45709412dae00d8b6a85f709cc17d42bd857a0ae41b24b6d9ce61cda102cceb19ca08146744b6b80460ec25b4c8470d9a2112439c87301c52d9e0378241042e39025b2c24104c51c1e30487068bd715cc2f5842896c7010406d4b6181da006c0344b5f86fa0f6a406c5a312ae1d3c30785e4832716940c983c68fc31f841e38011002e18d2320c47f0c811a2e18987e68b8f02d4076457d88da124a177c2ef03461a2c14c86b710190f462be83d10b8d1f3e0a184e48a83150407d8e730f9d1cce35486150e2d0b6e39982da96bb0cf41b2480d901a0cda3c0c3110f012d6e17088028f030b843ba450d8f0214325acc5091ae528360558a0c96af014c5b24b55805a02c408780a101f6219c02f4b53888627925a8c47506de0f125a7c0b101f5060e107820b03060d225a6c4150ab6127a5a5c44f0102007c21c47ed8c2617d43f64a118a3a2842372c47d02da1b925a4c0a102aa312402f4b4787c6378a5a2c2a7054a356a5a1c4d51b31145628a805e96830dac4cc496788de259a40ec24710392cae3028f128a8f146c2a3430b86162caa232c0551d45118e23286b508c5)) (q (ReplayFast.packedGroup 6 0x2ebc46a417f827a04ec0bf409d81e2318401782a30146017437887831d220634677818919da074c15c8cfb19be027406f86d719c106360a4814502ff05fc66f418981460d0c1228b75065e085410b818c81e306fc15180e903a207540e681c701e2337c5ae8188831b33a417a8df6831333b40748ce319d60d3467d818909a6039c390859b05ba224c2ea8894831333b40748ce319d60d340c48ce1028a051c1b28cf9111e1354679840507b106260748ce3069a029c67280b3090a21cc39085510b360b743508503080a105467982ff19ed03c60e381d1100206fc1518ced01d2338c0e68ceb069a029c6728b35166605240a182bd05760b040758cef19c204bc40a8859111e20ec54e88171126091467983c307823abc3dc8189031a03c20eec3f1014a11c45ab41ad88f6052409e82b919de338c67680a1068a1eb474e8cf10dee10242ca863119ed05f60a5814d0282337c06f8ce282b3148c1b9414f8ace120c679408788fa11fc239847919e633e467b8cf507fa2e62000c001027e0564671400199de094c00080e903aa07340e88ce319f633ac67683470ca2029c15382630ebe1d6c7598783090a0cd467086c3053900066778c61029e01b4000800d010e338409d8ce301be017467d86f103a63a443418cec829f31846778253029e338c09d814119c233e423f817d005e33940e186e5014633aa0bec14119f211fc09d882504a6015471e80a3014a33ac67b81cb19da1a0c70e86f703ba018a0a7cc6119de094c0a880a101be33ec0e781d3039233ac676836519ca0d1c37182a71d16053c37888930f0618ea0acc145029a338467c806d02b211fc0ea81cd03a233ec6758ced048e1944053834d125e3a7c1314159829a33e423f814519c201b463080a10bca091c2ce84ac829f318406f8e8b19f611f42d98cf281bf056467781ad01be33f463080a1029e3394017809d00ba338437886f3028e3a442aa8cf901ce038c26984d5002a33cc2de83d90fb22d7c1fe8cf119ea2d4c67b414f81be33f463080a119de05f467983e9029e3a7467c86f1028e3a440bfc48519c1056606f8cfd18c202846778ceb068e05fc1518eb702b23a7c3e3820305ea08546fb864b0c9233a42de85fb05ee33cc1028ce1029e0a720bfcc6119de0d1c12280a10dda33940178b75042a085c674817b1bea37c41068cf30b3e18143ea8cf481bf31840508cef0b3a037c670814719f21b0c12d8ceb0ca205fc36c82a30ebe1bb461c86e319c9096e63080a101be33840a3859d19de096c0d6c2a70359096e6778cf90d86028475b8159066a0d140d6c1cb19d905fe0508347035a0cd20bec6ed05463184050815119de16f40e181c519d60d946768eb7068e224c74f859b05ba1754499414f81420fa426a847b0eba09140e18cea81bf1674630806d01be33cc2d0847d04b5037e0a880df01de053c036859d0c42318459a8b33050a00940bf817302f6138467283db0b7e3a2c0be8479070633d2142c0b319de167463086e508e611e467b8cf5050a3394017809d00ba0a9c37c8ced1d3e072c67583470e2b1944131428586fa318459a8b330dda0a8c47f8cf100a238241fa8b29050a16dc58f83d28ddb054467781c3038a33ac1b28ced068e0a9c43446e5816601b42328a15054e00bc5e145e596461b94679459d8b9a3184045824d04a6091c6748cef19d605ec0a48145029a337c670882519f2070c672802f00ba027437886f905463a442ce81c1181e271c2cf84d319e616dc3ec8cf107762ebc1f788a10bca0ff43278cf68dcb01b447e8a1509a600c43ec8cf08a1f014c12885a30c6a198c00289b68707143c41b83828c7b1b942de863c8dcb134c01283db0c7b1fe46794631814a2e922f4c46d06da10b2256ccfb039e33aa17fc11919de0ef467385e908de0ef467380e919c60d3417f87b7029a075467c8cfb0aa60f9424b43bd81d2338c1de859f0b4e169467e8cfb0c7a33d40a28ce10dda1e9c67443bd82da06d43a58e1d0ff2039a198c16d136a06d412185a503ef33ac0f38cfa823307dc67b805901d2338c23780a90362339c153834505fe0ef43908eb302b2166c39c8a6b05ba0b640aa811900da1c2c12285e8823304643988a8d0fd61b1419843bd81ce038c26a829d10490bfe0748ce3015216542ab815c83630a9c0b6824f03621d2c7328e1d1daa003407141f7854e10540fb8ce702da093c0d8878b0e96338470e80e709aa0a760a38cf883ef0a9c0748ce3068a0c740c380df059e12b467881cd03aa33ac1b281f7077a19e40bf8b2f053a248c4b98217031e33a44d98a29041907de0538245054e0d140c382150356080c0fb875f0eb61d8475986af0f06165424282d9065e0bfc0aa43bd99f60a9c1a28631077a26cc4d585dd0bbe1b6416e85970ec10ef605382a7068a0c7406f82cf037e0ef46748df705ea0a043e382c70f0a3ccc34c86af0ec20b7436c85d5143628ca1dec059042e2d9c49a83bd127118c60c38b6f085112b615380e919c60d1418e80df059e12b459781d5070e03a46718345063a061c1678cfb07760f842c48a31039a0d92256c2cf01d207341b289ab03aa0f8467d4193854e337a074c2f30fde010c0e38ce519e200f42568cf306d603a467d83e1175e064c67b814119f211ec26a83c50ace10543cd8555072a183e220849e8bd3) (ReplayFast.packedGroup 6 0x4fc0a48145029a338c66f8ce1104a33e4050806d013a03c467981090026387439e8c0f19da134c0f28f0319d633c412180311c79004e0028cfb002e33bc0a68cf90292337c0a28825027e338c050809d01e233cc0848ce100da000467380570dee1b8c67280130e15042623f847719fa05cc67a40138002339c121801281e3005c677814519c201b409f8ce30142053467c814919be20940028cfb0002339c23d84d5138e231c70e8ceb0dee1b8c084409d87ba102c1ff8cf119e600c451389c6802f001467d800119ce093c00b8cdf0286052c09e8ce119f2338c03680a1013a33ac0a7817b0e6a03c20bdc00119ce015c47c866319ea11fc23d8cfd19e60ffc0b9c37d13f5053e1a281e519d9027600b8cdf027a338c050800519f60d1c04e80f182ba1544541409d802e337c09e8ce30142050c670806d029633e40008ce7049e015c39a85950cc61e7423d859f013a33ca00bc00119ce0abc127800519f603c40bf8ce3014226e43bb80168213076c67240f18e42254c0008ce7055e001467d880f1426028c00bcce50027076c67540058002339c00980050142338c09e8cdf028233e409f8cef029e0abc2d283e909aa1ba400b83ca800b004c0008ce7000a33cc2d283e90fc2093c6778265010f394c74e400587fa021c67a80710002339c04a8cf900262cd4599850f19fa03c479f86e300ba33c46728029000a1f641ba8e090d36135c2cf85b50cfa18d44ae8287049233ac4788ce881e301c40008ce70de21bdc61c87cd0b2a23dc677813f028a338c67084a50a1215440ae86cb0a85021e1fe808681bf0944359408786fa000467380950b9a2cd459983b705fa38842cf8b7319e200c41f7805f0de239d44d68ce9010e2a2c47d84b5021202360c08212810f15ec30285c28027023404a8cf908ee33d400983dd07de2dcc6784013810e33f4046809519f211ec67980130de211dc67a837d00be00a401883fd19e20bf4225881b093d02560008ce70296053466f880f19dd004e73a80f71d2202540008ce701be167c4d681b3036e33a40b5801301e2337c1578cef029a33e4607847709a6290a078c1430296338467c847719ea0df43028213087e0bd43a840df9d2202340008ce701be33bc04e8cf90296203c66f40df829205140a68cdf104a33e4607847709a62d7c67a409d88ee33d41fe83b6800306f4748800119d6073c0e681c3039633ec63081c719da05f40788cef19f21bdc2ca809d19c602841a2815d0c62154467b84a509460f741fe8409088233cc6788baf1681027609e819302fd000600080a70146004667180e918c100060de801119da07440e981c518c233ec672805301e205f437c8cf91d3e071c677824511f233d40008cdf027a338c1a38a23040606fc674821519fa05ec5c44001802233b40e881c719de091463080f10df23a7c0e98cfb02fa33e461c8053013a071467281bd01ee3a4400080df19fa338c09d8173104a09744e3821719e637d467441c7837a3a4404e8149028a099466f882519e600040728cfd0c7a20ba0b9c13d027604fc0bf8cdf19c220946778325063e039403680ff0a723b52008c011069a0d0c4ec8ce2802306f474880110ebe1d8461c859501e231840748ce302ba071c0b98cf2838f15440748ce304ca33bc0c48cf90aa608120c4c14b028e337c412868282e715440ea8cfb037a197c04e81730b3e16f412d8cfd0002337c0a4814b19de33e4361847f048e18fa0b9c1c1004a1b7a008c2cf04aa02740e3801119e605cc67281f50b6637c46748241106105ce0b981c9105e33ec0df8cfc8023071c63080f11872014c0de8e91013a0994677824504ba06240e489e119f6167c0be8cf908f63b54008898c831308541228c61059e09540de865f0f06027467281f50312085c1538ce919be05ec6f8820d0296167c2d785fb19f233f43618640838f06f4748809d01d207540e38ce319f633940df8cfd04c633a40bd8df519e601641328cef04060854106860519ea01c423a8bb684cb05240a2814d19be20944e38cf8837b027437887350eb603c463080e903a207340e38ce319da33ac672834d014e05742a881bd1be233a4131c241042e29220dec1d519f6073467581d119da03a4671834d014e06fc67e859f037a16f42dd8cf304b61b641328b6519de08546748149028a0534106896119be338467c85fb19ea13541e6425b8cae08163bc8cf6837f091c38a40f181e233ec0e781c919d633940d6c0a30dc503c60788ceb03863394017825b1386018c67183e9027a33cc66f85bd000233f2078c09d01461f0c74e86e319e20fa46728cf313c216f43ec8cfd09be000466f409d837e03c4630809d038607246758cfb014606b437887c31d3a33c41f883e9040a33da0d6c0f1013a072467d817d19f231840e18ceb01460714676805305461e0c748818d02fe33bc6718b5d048a0d0c06f833519be03ac44788170a7e2eda04ec0f118c206fc1518ce5005e027467581cf19f6096c3788e91031a06b212dc05d00c602941f783e919ee33c4102ce0919e506b667780f119ca027467581cf19f605f467c81cb19da318401781bf03760a8c59a8b330f063a440bf8ce301420d1406f89c319be1bdc0a182bb058203ac2ca859719c22a740ae863105ba3ad4679855119ee1a8467483e90a060c3420481ad0fda))) (q (q (ReplayFast.packedGroup 6 0x13c5d4428b809e133471580da851309bc14940138c26004a143c46f09250a1601b83930e0e01e213bc18f0fba1da4539858c84cb294c52c838b14fd098e278899684b7104c24e400388de000a123c3111591088e203810a842f24346b2421386322c5a102c38107a5080e00e802101ad07de23b883283d304d4023813283cb07f41b141e38bfe18b417c41df8c2e1fca0e8c0470101037e06f8a1b03a2177c2ec8aee83a3286c0e88af483a717c40fa41d18b0e286c57041cd804a082a0d2c7f50775066659c81990fea0e7c0d241cb871e162a0e3c3ab13a507161888781009a2d6a0dfc31b026506f618882790f020b8413b835e836f008c00f80d4836b1adc1af41b398f6193c63e41b18a662b020d7caab0a6e2b120c9cac7154e2b720c6c1cf06c90626336867b058d05fe340897682fb0c543fb417b8af615d42fc417592f219340e7835e82e71874250416d8d0a2cda083c30f15f6041a0a7c6790cd60b1208cc6b9121e0a8405c8047025a020429480d682130a244448327065a21ea078c115006903a6020876e81cf0c445ad40df90ba218450b8a78812b18543de408f88a21f4a02bc4410859005e23783df0e09004e2ba83b880230dd41fc400f8dee3a72006c43f0876147c21240058b6e16fc33e4001800233e40078c6100260f740068cf300d2007c38f4001801e318400983dd000a33dc008800d19e600046738471110a01a4672801f008a0f54678859f07d6023c4cf81f6801f004c1ee800519ee00440068cf30002339c1f683f119e233ec3b387d9147e167c2d684d309be33e467e8cdf0212094400788fd0da233ba009c00519ee0044009847119f2005c04a8c60802f001467b801308da33d42388cf9001a33cc2028b988027039c630800d19e610140028cf7002e338c0748cef029a33e42a980110026023c0008ce7110a01a4672801f008a05b44cf83d319e218d4675825103ce33f467d80df00ad03a60028cf70022004c0738c61001a33cc0748cdf080a137c0dc40e98002339c0028cf70022023c1278370811f001467b8011001a33cc0008ce700e201b40478cf519c20df40a1814519be33bc00784d3080a0f4a073c01719c6001467b8011012a33e42a98e9d0dee1bec2ca860b177d018636a86da8087182c2484017800a33dc00880130002339c021813b027e31846708cef00da093c0304011814a02a400840138b3e0034679801318c2101400b40df801a33cc1be800119ce093c1248cef19d205140a689f680af001467b800119ce015c67a8bb906da12443da87b30f621e543d4866316a610b4124824319ca17ec6748ceb010f05d4111820c802f00346798bc507a9004e2cf800d19e6021c00b83d5076e0dd467a8cf100e2004a043c00119ce093c0d78cef010e063200bc59f001a33cc0008ce708060fdc67d8cf101be00c467e8b5700de01c467487a719e9004e0188b56801b0004673800d19be0524677824f000a33dc09e8ce30152004c63083e708de1b742d3881d19f9004e0008ce700ae001467b800d19be04f467180a908de050c670806d029233bc1278ed51cca3b44009801700d20a8c0228b6119e2134c04ec3df0e89004e0028cf708de003466f814319c201b40008ce700ae04f467180a9029233bc1278ed51da20272006c00519ee11bc0008ce7001a338c054801309aa33e40a6814719de3384412824f055e01b4232409d87ba10642078cfb0e1233c200bc00119ce22140784013800a33dc0068ce3015211bc0098cef028a338447e800119ce090c675801319de001467b800d19c611bc054800318c2000467381d903c6339467682a90779004e0028cf7001a338c23780a9000631840008ce7049e003c2d28cfb03c2339408c8012801b001467b846f0002339c021813b028204fc6308ce119f233bc05284d5085d001600b814f19d6003467d800518c20004673841503c607646768ce512a205b4677814919be0aa40da83310b3e0274679801f07b2038615684a4802f053c675800518c203a4671800119ce2cd4599874b1c3a165c799817301c2337c0f18ced002e1cf41548cf919c2038c0738145015a134c26a8cef058633cc1278345065e0f646ff833505b20bd4012837f0d860a34145835d19f903860008ce7029233bc127814319c20014630814f19d605cc0ec8ce502da1d2c79987470a8a003467d80e919c6078c676834f00d20a941a280e1175e0074014832f19d22e2c0c84173800a1054630414f800a318420a84a5094214940008ce70486003467d800518c20d3c0348885175e0f2400e801f005233940b6809d03661d1c2a28191042a085c674820d0c2a11a4302860719fa17143288aee813b167c2d28e0519e5005e0a6818919dd00360028c6101d2338c0008ce703ce33ac12180a7000a318420b800119ce05cc67c8109013a01b40068ce10286051466f8cef002e0abc0a7417382e6052c66f4173828e33840a68cef0002339c15781df029f395c0a7410988f60424679414f99de0004673800518c20784078ca1319c902760028c6103c233940008ce700ae1c2c3478e1d12a603c404e8cde81e30004673814919de07a467682a5136902760028c6103c233940008ce700ae005c412814519de06c40094017800a31840008ce701c60aa4009c1e919d900160008ce700ae001467d801719de) (ReplayFast.packedGroup 6 0xc441768aa9027e0d9c0d8c1db03ce0a84266891b0da61a220c9c1b10325129e54388ec843f18ec14d41ab8a0206ac578821e835706ac10f432d9236188c31288e284e71b1c46f41e58d8e23120f1c6c7117106ae17684e315520bbc0d5859b060e079432188b10bba26146e741ab95520bbc17684e303560c1c0f181e583ca2314253886f065a21fa0f1c4e305da06ac18388b910da21f4196827303c5129e45f884d10de21fc2b786230bc1079625387e30af2213c46b88830bb207920f1c2ed155206ac459884b0ade188c0f1421f9146087c4604221871a1974492421f916a129c55482ef11c21dfc46d4131894e130c3e08131043e05e40c386c7152e08844b8421f89861f0409886c7152e25c45178075043d1ba62448a9283272adc575853b032506c655381b103251b9e4c783df19551b963648a7a8dc71b2457b452392962a642918a048dbb0a6414d804d1c211a061c687db14a10a4e149802301ad18ce34c81bd867a06f2310c3fb0709186e6e48caf07de36ea309c681054106ae18882670c2618840ce81ab0e9917d647286c711d1138e17683110f02039c13c869909c625e405a8ad28af3236c2bc88d68bcf189431989d48333186c0cc45198d56179a0c8c5190321071e0e3829a8a930eac35d43a389c20e8c0cd4543930e2232203c4071169071e33d81c6873f17d41cf44b18a3615220adc0a902b5000e050800286c71aa42a14335805e270a180c51f06c50236180808c85cf12c419a417585ce05d2271c27909c5057e050815e8daf029c5db45798d2215e20cdc19b0c011a06027874c8b8f171c076827f0ff90866175831701a6188413382190dae1b7474186808dbf186421441ab808e01040d581ea8dbb099c30982eb033a1b4406986d7010206aa10cc19d04323a0c36bc19d00d207aa210c43b08410e2e1c6838b114d1a060ce868112211b4618c88bc838f09f431d81c7163512ce17583110cf612cc2588ad68d97099c0fa46c384d21aca2bbc14502690e7e33c827d04fe0e7c54a43978aee08ae11580828033006430483968d7b1f3c3ef46b994d2105a230c50908c11ace5dd81f28a6b2e145c78bb11add06be0d7853514790e76175839c874b05341b0439d81a20c64270829b074a0e7458d458b8c0206840cb858a8c030c642cc82a1019e2c6a2c5c3190b162c6c14d454982ca152214fc27d053d178613981e288fb09cc30043a9875211f22efc5e10bbe2902347c3a304fa18ea341c6e7134a32ec1f58cc88d03250c0fa4677959e14cc55c4667845e05145ca465f809e035a2e1c26f0c69042e28d810a8aff15fc2e146518d421402320cb1501ad15de024804d027111f629585cd0c3211f41e480cb0aed0b0630d82c08c7f149c717463d84ce14e22a4c5490ad115de2e685770d02100433b86710cd618f220bc417158507a60f4808306f50a9625a82a486ab05841b0418383060d52210c4af0a3a042c05b84208c77034c31d463d85ee0dca11ac235112918ee06680268c6b129c06186ee8c630e0c27244b7896e2aca183c27b06122a2417581a1060e0c2c316c0b701ad188613d82eb1675184e17583168c1b14940b6460183fa18022ffc5ff10b5181e1208d8a8b1b163409b45ff85a221aa2f4c06903e1179602280688b77051409f85bb125611745ca45e3828a3c8a2eac5d510790a7e101829e8bb31fc43f445d58186216a2e2c38f113105b630e816c83c707f40f145bb894224aa2dac6d314b516be23884908b5318743f945a7862a14b4399459d8da627b22cdc2eb04ce067418b8eff03e9054e0a9889e8b1b04ec09c458b819e2c722c1c3e31b4515e62b785a88aeb0dac1c945458c3214fa2a1c6150a7f14944024539862a3baa29bce1d12cd148e0fe86bc85730e342b582b8844301d4110450f8a3a202a286c46f078913c60998431025d138606883190eea19ec14d44d78cba163a25dc56b039512b635a84ac86e30dc466b8b471bd112b65bb842286e328641b88ccc88fb18641d48529137d11e651585dd13e1119e3128a9680f711b42228491124e01ea232c79b0aaa0e5a10bc90d042e340c2248d6a84c30d1c13042e98be60ba2230c32710ce0f32219c0ab07d6178a217c06d0cc5105e2bc8ade881714d42998a5e880f2114061886287ff2c0c58585cf15f10fe637b882687a3387c5bf43cd805a270a18bc317033a0a820e5c38f0cba072a1e5c0230e310f0e2338a4b08c106162c1818487830e3456643bd8dee06b217dc0f50952143417d425d814e09745c0815c87570c4c1d588388777379c6c085531bc90eae27783131475067e2f9819e8357073c74181aa849f2dac085424b849e092c6c5438389b6050c06e408d8cde199c33a867b0119042e1118420817f02fc085437187ca27121b1c43309750d7618987e680df01bc5cb434d88ea26721a2c3fd09410d0e22185e883bf1aa40ef409d88de027219ac52915610cc60158b86865f1a6c1e84327821e2d3a192c12503a10c7e20a8efe85df17cc1774105861e041205ec01b01790c363068b2685ff0fd424f42f7809a1f2a170c09b17550b1e1a986ba858b25d46e042b9857229420ccc5f50331080617e8200858317d453042bd93221b1c4ca42bb8c3a1ab215cc9050f810a262c6876b05110a9e03580530132268a152c54d02050a7632583488527)) (q (ReplayFast.packedGroup 6 0x140e18311032e18cc10f837501a61604478864b06a1034e1888a350b3503360028029099a039a002c17b04b606ac0d88029062203343c0890f054207c433d827d10a2034c10f81c1000a0bf421a84a100b903360bd81b10d5200a418886850342065c16281f305b607140738279019a08ec259867d057e0d7a16dc17b058a07cc0cb81a10362096c0d58029062212cc10f800505fa10d425085e0800b15ec3548685070a00142df879904f62ddc1a842c583620b141888029032e068410f817b05fa10d4250805d03562142162c1c311b2065c0d0817b04b606ac0d8802906220b14259821f0b020e141ec8581070a0c4425082db0d6a140c0b283a50ad10b6e34287bd08460e0413d820a859b050c16142c58c2a1b9212dc19d0d9506ae0bd81b100520c4434184f5066e242c5cd868f0342065c24e866d0cd6087c0d582fd00ba2bca0d5c3d9070905ee014817b062213340d582a0845f133415042038e2a234c24588a882f706c4014820302f608bc00985f90622243c13e82a101a6087c337867b02f21aa428184cb100a185c12d820b0e0e0e1430185ca84b7073c32e422f84060c440ed865d0a05080e0d886a900520c441a0828d0d422aa45cd86eb0f02243c0bc82a10b8e19ec33c827d01a6132c27a825b043e1c240ef8717039e08bc10583d917660e1416282cd0b06180c10182a90bb216d416d89b48dd70c4411cc1db04711a3e18883370cde166e266829a836300a40d8853b89ea133e56d8ad087431be4648421781ea0aa442388ad10aa01d42cd40f5842e245c4ff8947150207f407a8d56859b2bb43768718843323ac2ee88dc8423230c466853b11dd06c61888029059a243c13e82a101a6086410f867503621a3c26783a114f906c61888029059a243c13e82a101a608643c08179043e084433a85c706821a14146850309961a8434181b10d761294177807f0e12073c30f846306020bf42a78bb3040622ec3754719937631d2101c2030b050b36410821900520c443428503034606840cb871f03b60cdc33686690cde19ac14d821f09961aec30f8bb3099a1c8438c82cc8e430f6422683848e3f140c18882388433086401441b1805206c42fa471985fa017210fcb1b043d1c56244848f11551b9629484688b4b099c1b342399c521a8a014c0290a021a8c18882eb1c51080e16f85970dee08e410187530dc9168e30b823e80530bac014831104ce168c14f890f02f20a8433c874d003e169427e83630e29169655485008b4714040ed82eb13ae059438c45a18b42168c2d28dc28b43364c2d08d9c8e332aa40d0831105d6076c19b866f0536035c011802913ae0d8c335819704ce091c19d87158416128432584b1106d1c265548a6c8e0f0bf42d683508e0b3a743a980a11a291be66c983e71b2d0e061c083d8884f192c21346eb9982274466546e580620aa468046af8c9608ec21346a386220bb41b3468385da0cdc337890e8ca3013c32044c19142226c44c84c1113909666bf8d751a4a0964661438185fa0f4c2dc89a9070118ee64e8c9b192a327c63783070b422aea2fec90f04fa29b216cc2a90bf908e611c82d90b2e1bdc3a98d1f07da34822dac24904a232a2157ca4d121235741578d988b07160c2da40298bea194401446258046007c06b45fd85b208e43b98c710dd63202014c0290a01178602e88508bb3322c64683df191116d664c8c9307be32522c1c58307da0f9c6d045838b0636922cdcd1d07da346a2c2c02d00560002183cbad192d07160e081f28357076c311402995e60bbc554834103560b3c1888685051a13f42a88029066e166c32186690cde0c1c14c829b034222144bd80d700fe008c1d983d700ba159c4e6861f089a071416f86af0b2e1ce437b875306e2345c1f48d0e86e302840ae41c58bc217641f0858480bb1a0c1b8402989fa0d040d582cf0aa20c4414681c50ace091c1b3814503b6079c0e782a10e9a052401480470b6a0b7c3b985971cea1bdc4e1805d0ea6022c6858cff146e34322dac63b0e7216d22eccca1198a17f465e41c58dca3bfc1a081ab051a18ec0e24585998e333c2fe8ca2838b13f40e28165048d080e16f85970dee01743a980a51a4e0f8c69141c5868206ac1678aa909fa1b9410182ef0d4616140e2804d14da073c00f85c707ae011c014828d028a0d642ec86248ddb0fb41f18d688bb30b7c2cb86f713861d4c2ec46258e7215441a085b585be1dcc74885b50c4a026c0ae458586221a1406b874d04fe02ec2c281db0cfa1b9e148835e8dcb13f40d582cf06220a840ed865d82ca0d9a31dc6af05bd18ce0278051054118ae31583ed07e23492315cd2907de348a312cc6318ce1cf463246239c520d9a30dccd919a217f465245e199a6329c2fe8cdc8bb3344c1f38d0e8b6b31b4642873d18fd0b3630f807f08c50ad66f68daf0bfa37aa155c2cd05560f7c15a45798c3615e41f883eb195515e665883ed1b7915be442806901a60a82271ceff05410b1616286e7134232ba196c4cd038f0e840e341b189ea06c427a8aa90c8618cc196862b0b6a0bb42e38d5f0ade091c0a084e28adf0534271cdcd07b213546e1432d8dca29920d8c4a71552190c1768aa90622138c1af83d9065a2aa417683110361138e55482ed06220f64271832d866e19bc14c829b03421334034832c89c7) (q (ReplayFast.packedGroup 6 0x3419980d301be05441ac898b136203d43698a9a81eb064c55789c9098629343e289030696269c322811681bf23c446c81c303b607641a088bb0bea272416f85970dee1c1431d82d918f1034e45d82b50be903461318004811301740d0802301ae001427b899680cb21e4363887480bb0bac4878005007319bc4838996800b0bac0028885000a0c442714027867a05f2002c027000a1a740de4027804e0bac00283110072059c29c805d0cea0a642a581c3147209ec4d4405d804e00e4175817d0d0a013611d863e807300e401382eb0b16067413380250da2017201cc03905de009c17580390746141201cc04d0072009c28281610d4501763848504809b00142758996807300e402682eb000a076c2828697066d013601382eb062214ac06884e10c66034c115858c80730bac01385990cde0c4400286d102f218041508505066e09f410586791552073c01c84a504a20df426c84df0c960d440b08bb30b9a0304026805d077601942478d7d1b5a368c6b38b0f197e0284126808880cb1b8c472822111690176369825a809b017402688d080bb23441c689b0809b01344c5403985d6009c2cc866f000a1b44282867b02c200e2026c6890442148a01cc24702920534272402786220bac01386750532068c18882eb004e19d414c86e70072009c18882eb0cea0a64002806509de1aa43558a8b0ce219a40ed864904be170406f4027804e0bac0268311067a0d7a026c02700ca0bac00284e70d3a09e43c083110dba070c1644027804e067403282eb06221974026800505d60194188829b004e09fc55680f506b2051427781a303b6070c19780df061623c446c84d3068201740a684a10a7e0d8c2268647029205ec5b482b30a6a0ad4124847708fe081c6bb405d89de2144273805d075a1494135405d81be134c02e84d909be0edc0bd825916d218ac1f68b831aa903d61888118809b009c0268065034608fc14981f50676019400282eb004e07d41ac823f009a035c05b802306220a5436e81db032e068c06088d9038613bc478885101ea0d8c56d82b304320a4207ac4ef10a2151c34284a10af20a9c26c8a8f0ad21ad41ea874903622b6c43b88e701ea085c1548306804f01941758005004e099c0fe4027921e19bc33d831105420d9c2fe813d004e200a0fec2eb00ca07d41ac823f06220a8448786790cde001434282390ca207f42a283b90d6a1284135c54b0ad107f6032800505d60c440bc81450a8e0c74487826b05420304277885115b60acc148829f055607f417c877d0f7e298c26387c907810aae4af85dd12d90a7e23c8a1e8523298c11088dc847f139c0024239800a0c440bc81450a8e0d6448786790cde19ec150868506c6139c320801f0942152c21c84ad0ad107d6175831100ca04660b2836080cb0c4417581190cea0a6c14c804d000a188c0e189a900ca13ac1e580d680cb046418882eb0cea0a6c14c86ab0d52214401c8a8b0a0a133425282aa807300e415b82910386019208cc005132e1a5c16281eb0232147c1c1854d123907ce2ce89ee82330bac4cb800509d61a5c19b82c5062204640f982390c2504662d4819d0c3a046411f41f385d6265c0f582c5000a1a5c19b831103e605e40ed833b06bd07ce0028697066e13ac18884a503ea04fc325835f03b6050409e82a1121e0a7c71c81f283eb1a5c19b84eb06221a8c12381db0c960524150890f053e38e40a681f38cf619e41058463105613920f5caa9132d009e34281eb009a0a540cb80270b5616dc0f941eb83ea16cc0f542c585d6001418882c50f0209e434e899709d625e436e8ad2858b265c16282db000a0bac16542db800a0bac275831105421d3400f8aa907a90b1616282eb132e0014165c6970dd60cda162c2eb132e0014275831105421d3400f890f0cf219ec14f817905de2aa4384826704161a5c188864b058a187c21d87170a5e153435e42c5884e20dc35a854d0c610afe48781f104fa0702153c3ad0bc109463198b088493288412482a71a2e341c0508088849309441248db0853b22a436788ac84f71aa43558a8b0d6219a4339855b1c9613940a1813484b7236c1c688b48427133459e41c7939a12720bdccdb18d605ec64341c59ca62c9a0d8c6a90af6009e25c84b7004d06ae49d829c82f7320c669870d18f5033e01183b2800b001418881ab05da06c429681c509fa059c0be817b000a06ac0d8831105da071427e80cf038e05f429c81db066e19a4109823b829a16ea117c27311b5071e176817d0a72059c29686010b3219ec33a8679042605141bd86ff08be115455486210ad1071619684e0836300140d582ed0362071429c852702ce0c4415083970645071600280cf035606c4176817d0a72149c0b38311038a08ac2bb41c585da05f429c81670b3219d43338212836300140d582ed062213f429580d109c21b4414d8675100a08c42c641ab800a0c44175850302ce149c0be850101a205ee0a2813281a703440e340cd94f2295c2468a66800b0bac002402991462264246889e800b00a4188856f00520c44002822f02f60c440148005032e034c066863304b606c410f85810356133418541ab9192108c74681b481a718cc1bb821e819b070c0cb8311000a18cc0d5817b03621aa40148685019a087c011837501a6071413d869f0595071601481b102f6) (ReplayFast.packedGroup 6 0x2c0406882cf012e02fc275897906822b6c151854f01fa0d940ed81e7117612740a940fd81a20b3c4bc834115b60a8c09e82c3039207540e7854f117606ca05fc4eb030225e40138529030602fc07e82c3030a063205fc18106ba04c44bc80d10a9e06ac1b28361039e1adc3268239017e129400683c28357129421f813d07860b0c0e781b4812f265c580809702eb0a0419c830902e9025e35482cf132e1a6458081fd12f22aa404b85290e6618542d4814f067a185416781fd06ca00e409e8b2e812f06ac167899716020cf404b41b3893a0b7401485971b6a36241de8cd482a70b7401485971b06362466a86f70669025e4bc8aa906ba025c0e781b502a6009204bcaa9058603f404b41ab859e06045804183836e0b9a04bc33d004e192c0c1861704ce025c5ae813d03122cbc1a481ab087206dc1b941838c960cf401380250d6a1adc1b0813d03120b0c59781bb1bee20dc0e98350804b192c0c18439004a160401c4185828206ca0a9c0fd05862cbc0a9413186721a2c098414f86120d4c0e7814f0071060618a833d06a905de3548283037605dc0c081848457228c46088b511ca08ac47042398d3208de33d8b2484571a442e989250c2218da10fc2650da6293a10cc941031e25fa10bc2fd1e0611a2066c0cd15d21ba453c42118d0227cc2e18914840f2194363840682cb05945ae41fd850606ec59241f5861e2bec49541e98cd219820ebc56b0d1904061c5810083a7008c00f8a448387177415c41bd9242264c57e41b38276284203dc09f00f506c60b38527062a07a20d7c1a10a1d04c6140830906720c0c4f3813083470c5428c419584ce06520d0c1b70841067606c84070001065e122834704b9064e2d68a8f0ff505ee024822a82f3007403f4153837600e2014c203005104c616683048233119c548410b948e093a080c89b0b8a228207ec14302962842069c5dd1569032606980c91ba20fac6eb40d39bb2034c6ed40f59972376c1f38dd8819b2a1406640e78b9e23aa069c3df1ba903261f283e11ba502f62ef821881131aa411b4027804e2c02033c153111501764b48ace8073082c213402786220bac01c80050d0a009c403831701ce0a8414d830b034219d433784ed01122c6c069890700fe017403380c907360c0424d8463083a03d418e80bd03250326069861f0d76146c2b18361063a0462033c6790cde0f3c2f88f5a80bb0bac013831100720a840d0868501ce0c2c14d867501a600143378907011213b42e38b1b04fe19ec02e84370215017656d805d063a064a02ec35f038604c443b8211055d009e175803900ba009c18882eb00ba03f403382950dba0cf406440fd811200e2064c35f03860b0a02ec0670342068c0ce831105d600e40028685020203240be853909f205240e181db03b205e402e86490cd2097c07e82e50afe2b6c1ff85e713b505e617583110d0a1aa4069410180ce068401c808901ae02dc06f810082c31b1c45541318aba0e92080c067034200e404480d702020c740a681310a362e42098c039000a13b427c808902332b6c0c94101862203d60b281d6811313cc002406780720c4400282eb0d0a2a2433a866f0cf213cc069864100ce03d4133808881eb0c44171800505d6074c2fe408985d60c44171803902f200143428a890cf209f4279866f0cea034c32080670202082c12a8047003e1944483839f0182046418e814506b2053407a82bf0b9a104c2b4852515b62e3404440f585d60c441718685007205e4544867501a60014279839f0cde241c1a085f103e205841fe85bd0ad212c407a852515b623ac42388c3026222da0b0c67b0836126c2b0842502c205ec0c9c8470422233443b88b705f6221a0bdcad90bb609ca0b0c259143a1b34423821110aa22b403a8d2a82330bac1888119007102f634382b30d9a298c3628e3114822abc4ef80bd14590406276800481a714e4133805d82fa059c293863f028a053409a83a708ba15a201cc2eb000a0c4402e803905350176002805d132e03462fb8978817b15b423e405d80ba0bac188862281132a4c57a8aff09762a8a02ec08900ba040406f405d81a201740448005073a076c17584ff066e19b405e81610206053412340bd85d6017404480d1019223c42e3871102f60bac02e81db000a0e7427f83371c3206840ce81a30bda1a840e181d907ba0d0414681610c96091c0a284a701a602f42fa819706fa0dd41fe89c905be165c37b81931d3a018c05280311bc1064e30d81931935065e17581db066e386433586690cda00142f686a1038606841ee831106820a340cb852d0736172409a84550709065e11584a3087a272416f85970dee1c1430d863b03270b640d940bd8b4e02f4357417b85d601740ed800501120e7406884ff0b8e23c40e182eb066e38640b08247028a22ec6b68da71b9635e437a8dae817b05841238145074d022606880bd01120bac0028997022f17b41ed40f58af620da05ec05d062202f40a0814d03ad02f602e8089155a02dc05e80df86762892069c0d301be173c534867681bf06bc56a85331579034e06985cf082d034e0d78ae2817b0bac02e81db0622065c0d08089043e034427f83370cd600142f686a1155a02dc05d819d034602f40e181d901820f7414688f10c96037c20d80d30769037e32588f10386076c25180d39052))))) (q (q (q (ReplayFast.packedGroup 6 0x364c6cd81af03ba075c00b41dd86d61e6c76885550f6a27946c281d91b1a02ac32b815283af039c46a88dc835f18641d482c108d5039e2e880e68333032c5f18be5014a00c458c86f30df61554305857507260e646c9836906da100c6ca8d9b16be06bc2c48d9d1b0a1e1c2dc82f681cb039422081dc81cb028c6cb84cd1b22032c25e8eff192200c458c86f10de63a442aa85750726364c00a836d1b2a0bf426984df01ca3562065c3df07da364c0748c908043028c6cb81dd09ee0a742668d9103ae364c237805909ee0f742248d19064a011c0e880831af6043408f80cb1ae601b41058c91083200846cd819903b236142c48adb11b9082e0548b190dee07b62ca855702ad075e27b83dd099a364425e8405080632446cd803116321bc437980f70aaa07b422484431a3236540e88a8f021a047c2838d731422052c0eb41ed915a0e642ed88aa83bb028c014c0291b2d028e2518441097a2f9418f84cd1922364401881dd0906364c48c85750c121bec198805f1a32028c1ad8d8c83bb364418f8c911af60284252803107ba0ff402f8d930de615542ba41a583f6365a0c8c441094505ee2528d9682b710540fd414f82f607c2097c24b03b904161798d90820704f46bd40ed804e02d40d940eb813e2ed403c40d5822600f202ec13d1ab100f609d8d72806b05046cc40199b36110404182150042076447a80191b0a362c1c7839102de0642010cd9b1b1a07b432b814f044e181a00cc1d911ea36146c5803d0b1205bc00c401b816e035406d810d023e12f468c801388920a12006c00d003601a42028d9300b210546cb846f015210646cd83dd004600840fe8d911ae634e4058810f1b32154c0ed8d19002601b418e89dd0f1e36346c58225174e0414105400d83fa36446b98d390162043c03681510296366400683dd082a10642028d971b36364c06880a90aa601640ed8d19007e00d4076814901d6363c4ee878f1b1a362c0ec8ba711ea36140d281030a5a16242b4805c806b0f7408784d3013a1e7c76885950f6a01840ad400d8296366469c81fd1b2200ec6b9810f02a222144a18069004e361468c812f003e026c0da8d95001a366c0f38d8d006a004e0a48d8e801b36140a58d910b12084407682fd01d6364c00683e10026244a108c03b09a6137c6c980d106d60f843a285d508c907f6208840f008a17a40ec8ae483e7009c06c41eb828635ca0efc02701b5076e2248aa50e59075e07d80b31ab1074e5aa8d72839f365403886d6839313640e48d92839711b46ca41c989a6136c0018d58835f11cc0d741bd822a1d54593419595520d74321819483771a5434d8500836f175444d41b586da111c0fb8a5500f106ce26681a8835f193c24941ab8e6e39cc39c8eb301662dfc07d84d30343141c2a7418d8a121502004ce4b001106261f381858b0a017a0c0c05900e211d476a41778b9e0e520bac139026a02dc5b1405d80ba1ae455c4049809210c458382330ab1059623684430c51054e1ef8286829f02ac71f80f3042a11045c941319d2239a426a847b168a271a02ec6b900b9042e46286c7118103f61f883e51969033e00d80ce81d719b411b40d19b2611ec6cc40bf848618e204bc0970d8e0b5a04bc23511d5009656d802505d223bc1748aca804b00941174089898a163a01cc1830ac6077a012c4cf16020b3c0c082cf004a2c0401c826702c900e60128b0109ea0b3c013820709ea25e42e684ef01a22aa40138089026200e404b82bd044203ac4bf4097807202fc07e80970422297c1108abe81fb063c15e8221043203ae363897c817f025c4a0896b14e2255204bc6c7045502260ba84f5004e036434c84ef03fa25e42e680d1155219fc2c3803902ca076c1058089075a025c042800101fa03ac69b838f017d03f60c7821b017e0e3c69d40898a4a18540a7808881d709dc3f480eb0cb2196c37740eb8512072c4f489f9140227d40eb89fc817f26043638982812f025c0e5856b12c61b1c4b24097928a1b1c4a44039929a1afc0c782770fd200e4144856b153e1b1c550403993d6281c5048a0303ae282a012c2cf160206045808097004a02fc01c8996817f07ac4cb802701a225e43f285cd040e26244d880bf098e1f0431381bd1242266c364895a817f054c1c6856d0ad629ba012c0bf004a0a945808025012e265c354834115b60b3c151867f155203444bc85a70b9a03ac30b8183024e168c0c380fd1362087c26b40eb8b9a0d040138adb054603ac07ec5cd093a161c1d68027131226c407e828f043e0b540ed82dd005213043d2859707e60fe46d940fd893a161c1d6898913620a3c10f80291b0d03ae4c489b1043e131c3e086271336264c4ac86d312c500964cb8b0102ea009401cc33d06b900961678b01017e009419e84b50d3a19fc0bb89791552042c01c80eb165d00964cb80bf16020b3c012833d12f2042c07e4183862616920a9c98913620e340f982890432063c49f40fd92f22aa41b2836106ba053c0e782830c9900965808979155219fc04b80bf059e03f429781df004a0cf4085402592520092085c1b501d6073c16140fd96020cf458080d11552192c4f183d5017e0b3c07581410312202205fc097160213fc06884fc812f2c0419e82cf1602265c0c08097026203440138587017e03f428e84af0342042c0d740fd932e) (ReplayFast.packedGroup 6 0x1104248800f0f69010e0148d91014a001c00285510fae2cc468c83770662365437d84450085012602380491b22001c5ce8d19099a013c002855b1b32159c6bd8561042618b406b844b1ae62e446ca81110a122102024c0050ace35ec2ad8d99000e006c64880a101a2011c6c980590aa20f8c018805f0de21bdc61c81310b2a35641b881491032363c76a83291149011e00284f3000e07ca014c007000a15440678b19001618a200dceff09e607ca003c0050aa2043400d8d19008e049408f8d7b1ae601b40148d910092365c05481570e7230e458c8c9101d2032c77f80071b2610646ac805906d611bc05980ac809300a46c8801b1a3204946bd812b000a04342a88be317ca0c7c64880310142055c39c8c3900be0f74250845d139900a600d8d19024a35ec0958047021a0014014845901be019c2a88be317ca02840ab87390b2a30e40248d85035a363437f89cc809326bc22c8be317ca225c11380491b1a362c068806e805300a4033c1fd192100a600d8d19024a35ec0028551021a365c05481570e7230e40958be317ca00a43cb8d8504622c3202bc44108a2072c248402980b6006c68c812500ce001200dc005021a154400d8d910052324402b8d7b0176019c076c09909a20cc205dc0bb1ae6048400d8d91000a2f8c5f2840916de273206fc3f5094102ee02b8d7b0052324401580990036364403980050a4e04342a880ef05c204d439c8737063230e477b833100f20f74220828a80cf247c51f83a080af058c002403789be0e82014c1050037006c04f809901be365a00dc10d000a154400d831f01d23bfc6cb8d9307ba11bc0ed401b806e0e1c086855119221d646cb85671af6055c39c873718723bdc1988f3f00f224646cd84410ef5001e77f84f30035001600283dd000e019c6c880570052043405d8441089e346401b80db01bf0c7c64840db866202643ab40bb8946001a02bc007000a104c02b8d94816b05046bd40a3806201540508b491e7e1bc407b8663029a363c190814701f235ca02bc007000a0ff46c9847500ce364418f8c910062366c1b683dd00c61bc47348653129e167c2d086470bf6015c251406380c63242033c00708120012020c0a90dc21ed2010c7d116fd006e05a804103bd003e3708c90800f365c00283dd0042001c6bd80a9001e36440338c9101d201046c9802706d603645b1801b021a02e405d80b51ae635640518d99035605541a080db09a613fc2a7814d020e363c588810881b70f4404e40ad8152055c0ed873f1a32182c00c8490814702a42a981311cc5019e0078d911af602a400283dd16321bec3058067019e028c6cc85530b5d028e05680a2819f110422481d11a3102b601086251b222c643788e69000a072427f80ad013a045c6c940ad9b222c6437d860b0dee1654054800507ba02b40678d1903a2155c22083710daa1262067c111007902b658c86f30aaa1bc407b8e910062014c00283dd0042030441f881310861d6468c804703a2035c3168441015a35cc07180fb0d2606643dd4067801e364458c86fb0c161bdc2ca86f101ee3a4402d8d7b015200141ee8021018204343ac8d190256047c0968d7300da055c2a98d99029635645bf8b7b019e22d42be87ba801f35ec014800f01da3562007c00507ee364c2078c9101520f7400184d309aa3664007854f0a0e04343958b7b007b051c6b94029804207ca003cd97000a0f7401080071b22013c20783f71922364c014814101ae38446cc80ad1ab2135429b89c68053365c64880a5021a049408d8d191ae600ac19886f10de603dc77b8079106a11046ca8377076a066c0d980ad16f203ea003c00507ba00840038c9101d210646c98d9b004e0dac23780d9021a049468c803708921cb407581dd0e02005c3ca8176800f008402980a516321bc474880f7000e050406c81691b3204f409d813f08e235646b980df1b1e2dfc0598485085e0cac440853301fd001e086812502f5001601080071b223bfc64880051af613f426984a51b2e2c643788e691d2202746c984df1ab22dfc01e40058052036c0d4800500ce20f20d4c0db004203620ccc65306da0d0c50783950726144c2b684a90f9209d429e40db9dfe32440038d91021a12946cb80db02f71d6468c40db81960434023812b023e04b46b9806d114601a4067c0a917c62f94648805300622c645a486f10dee0d042ca8157090e198c12b87931b1900a60038d91019605ea003c02109fa07f4003849d0051001e067802117ca32440038d9708ae013c4b781a8800f036c6c983e7000e35ec0e48d990aa6227a003c0db1b26134c4b38e1d014a0f9c23780cf009e008400380d70f46049437d83311a31001e22080db1b26013c0108b51078a3654003881100be3464379813b1dee35cc03c8b7f021a38446ac40cf83320084067850517c62f9434b8eff162a16442c981f08333008427e40db809e00845f18be506f2036c32f80b91c0e15cc25c8b150d2a13ea072c0bb01720dd45f18be50b22386c0728b1481b70084027837906ea2f8c5f280db0332164c7108b1483333bfc010804f06f206642c881f08333013c1bc8375075e18645f18be5162a10a42d880e589ba0f5a06dc021009e0de41ba819b01b5028e0a58d588043028c6cb84bd099a13242658d9101ca13a427b80210882066464880e90832)) (q (ReplayFast.packedGroup 6 0x1144040893d0a4211443e9804b01020ddc21d831b17c62c4a039c1fb1af501ae1be843f0bf62a3c22080051a720bf41ee8029028e05040a687370e6a1cfc6b98d7b1b1e39cc77b860b021e08f403d820905ea365c6c58b2b092211cc6ce4033800a34e409e814303a635ea00acba300bd001e0028d39002a001a009c0b103d5001e6cb809f000a34e4019806b1922001c6ca882d1069001e0358c910026365c04f80051a7200cc0398003011e364c1d0818901b61bc437d8e910c1603146bd80cd000e36644e3805c800f001404f80730006023c6c981890df6182c2378377000e051c06840cd9af6000c0478d93091a033401a40c59b2e155c076406b83fa004e6cb80731b221d64648801307ba0f7c6c980df05fa118c00d82028027365c6c8872d0e021a9c3ac8c91000a34e40198013097a12fc07280c500d6364c20280df003613f2035c72d0e021e5476886fd089201ac02c80dd06d6027400b83950a261a440c585cf04e21ffa072c0051a72005605780b103d63562009c72d0e021a9c04f80330026005406340d18a0e03446b940dd88de037206fc09f000a34e4019840509be356403380af0e363bdc40f872d00f2031c6c88441097a011438e40dd88920f7c07540cd8db604c402e8d7a811f0fdc17e4067800a34e426984df164e3562010c567011e35ea001c4d300420f741fb840f0812364c6488d97066211bc3788e69078a00540018d5909b6366407281028043134c0028d39019a008426f8d59164e387437b833100cd033606e80cd0bca3242066c09f019a364c0028d390066134c4b3805f0e561bcc77b80df1ae6044c49b80790a0e110449d40e5800a34e408a855301d9037e2698d93019a027c0028d390066017c23786f11cd20f1400a80490007259c70e800301af271c01a8d7a819b12040fe83a080430f745cc83dd1b3203342f28020819b0f7417e80cd151e141c06b80dd96e6365a06bc4d3000a34e423884df1ab20c342a98489006e35ec68c811d0fad03361ee82fd09a611042288d19006e014626f8d58806f001469c8b270e3604ec77b89c11af5008664880d707ba0bf426980051a7200b46b980510882112c2288d97006e346404f8d590226008403c4051876e0ddc17e8a8f0a8e284406e82ff075e0eb435a8d9700a217ac56d80cc81af0f745cc40d1800a34e408980b10de203dc07d40cf800a34e46b98113192236443ac8d970197159c25140bb800a34e408a809b017611044e087430e06165439340bb9ab202dc0028d390172364422387430aa2105424f40b989a635645b88d93169a2d0a05bc0051a72026c59381bd0e36154477b89c10882111c6c8840d093d02ce0028d39089e01ec68c87010e063acc2ca80b71ae602cc0a188231ab2134c59340b78136001469c81150e4e0b82059c1471b26001469c8d99009e02b6593804880df01bc6488415094101be0378d93000a34e402d80a100ee1bc437b8595015a043408a8d1916962e7428889191b3204c402440ad8946023e2a8815680ef00141e68d3880df364c0a880051a7235cc058810f00de324401680a1011e1ce439b8c391ce6017c07d80771231023e0a88d9300de324405080051a7235cc087872480df35cc0028415169a127c6cc856100de346401f84f1010101ee0028d390882113c4e08d1880ef141c700406f800a34e4019806b08f601642a880b10226159c6bd809b05c201dc3898737042a39cc07d823d0a0e0bd40fc8439039a362a027c4d50093050c6ac4047829a36640028d39027e35ec0a280a71ae6043c284815716da0c9a021c509126d00be0028d3901e20d1c0cb8d1902ba085404781cf0e69006e3ec801a8057110422283af00963462014c0051a720504014401b8aa2365c0028d391b220d5c6488b19014a002c37b8d950b2a0bf4201801b08e236642ae8029828e35ec6b9810f02ad006e6cd8d9719222c6437d860b0aa20fb43148497088211246c6814f1a31002e58c800b02c9001e21c893d0882346404f8490800b001c0028be317ca010c01780470036364402784cd06ea197c1bc8b310172149430c821707aa15cc25c401b80920014003801b192200bc68c802b013215440148d970ace156c6bd8d9900de365403d8d73015a0dc41a081451b1e0d1c1348d8c815b1ce461c875280f704440da406f800a010c023800705fa139c0f94029808e010c002800700363244014847108da36645cc8d94809300bc68c8043000a001c00d8c91042a01246cb806f07ba0fdc15884491b2101be0378d950092365c0218005000e006c64882fd17320eac2738d9901b211c40148d91009e0de40d3874c80df01246cb8215000a001c00d8c91005e346401580430aa211b403d802907ba0fc46c88d9b009e133432f80e506f1012610a8005000e006c648802f1a3200ac021855117c62f942b3856107fa35ec0b98077139a1ab408883ab1ae60bf41e980b706fe088a017c005000e006c6488be317ca38e40e8861d00923614017806f1b2e159c2ad844f139a35ec6cc8d95045a08a4050847700e236346c58241142901be002800703a2149471c8043090201bc27984e7099a0802037c005000e07442928e3917ca05b406c4049800a001c0e885251c722f8c5f2821c80870014003801b192215446c980470092365c1d0846f014a00a46c884cd0086) (q (ReplayFast.packedGroup 6 0x34e40868115173a3462017c10d00ae1f5a014c4470e75005e6cc80031b2a01046c9805908ea00a400b8d9707420f7c1f28d911b36079c0f08d8d1b0a00bc0a68d8e805f02a40018d9500e200bc24786d90dae1d6a00bcd99002e1c3a014c0051a7236640148c91005a028402f86f101ee3a440018d950082364c23a805900e2014c6ac80af01c6198c0a3814d1ae6363c195823c80a7052c6cc4007800a34e408a8006805307f400b8061094a000c6ca80411b2611d41b780170052364403080530f6601741e3805900e2365c054857d1dce167c317864b1b3901866c88017000636540208d9308ea001469c85510ab6365c05484430016124464887b31dee27044a18d1880bb00a400b80031b2a01046c9836f08ea1e6c76887b500a615442ad8d970152110c24840538f52000c6ca803d1b2e127c22081a1085500f63d48052805301046c980031b2a001402e8d38802f01046c980031b2a001469c83dd0052005c01e805d89a6136c5a880c51ab1005e0028d390052364401d83dd000636540208d9306de11d42a8855b09f2365c05484430016124464887b508323b443ca8d9b002e039c1ca402987ba10242078d970152003c39c8557005100f61ee80031b2a01046c9847500e2001469c8d91007a10542098c911b36051c0a58d731ab2043c051403d9b22000c6ca80411b2e00f420c8c9116321bc432980538342283a01ecd9107ba364c6cd841b007a000c6ca8d97088602a40028d3900760dbc23a805900e202c408780071a32017421980531b1a36140a689310b12363c3c887ab0f1e144c2fd8d8b02d60894106405d821e02a40f687b680a7000c6ca843303b23632020c0031b2a01c40028d39147e364401d836d0032365c054846d088601041ee8405080632446cd8b1913321bc437d858901ee194c3058d85085a051c21985fb1ae6363404380b1047a285428a81ff1b15010600c84d900360fec53a84d90a0500662ad84828007014c0208d19003235ec0028d39022a001c0018d91007601bc22080b31922246406d4053803235ec0208d19000a34e408a800701360ff450684d309be019c6ac871b037a3bdc2a8807b093d0106029844f1b2e01ac22a8453000636445f18be500da043402080cd0de22c6464885491dc10106029844f1b2e00646bd806b1b32154c23880611b2602a4220805d05fa12442028041192101ae0308d93003235ec029844f1b2e02a40028d39173213640a383dd080a35cc6488b550a0e3954035406d803235ec0548d9900f2154c0ab4061803235ec029844f1b2e11040028d390006364404e8d7300da043c055807d00c205346c78253049609146ce8d8d0c0a08940bc820c80fb001469c80191af602746b9810f00da0184029844f1b2e114c22080031b2201f4099830f015605346c7825304963674302820e81570f7c2378059015203cc3698712813b051c030c053089e365c0018d9107be11bc00c8d7b015211040028d391b3201e42a981570922043c3da8d731da2013c04e405380a6365c0018d91000a34e403080ab09a6136426d8d931ab211bc1ef8745018b387c59340ab80c2014c6cb80191af6001469c805d0156364c54782fd125a141c2028d7316aa3242055c0ab19222e4c10a8741021a00fc0298d9708de016403080191af602a40028d39028e35cc0df806d0162148421e814d1b1e1e3c6c5860511ea36746c682530caa0982055c0531b2e11bc0018d9106d6016402e80610a6200646bd80a9000a34e401d841d16321eb43788e6901ee027434881471ae601b4058810f0d8203ec11e85130a1612ac13785710ed9018600c8d7b00a6365c05480031b2236642a9807902ae0574086874119220fb4020806080f3000c6c887390e6a30e40668b19192201e46c9840505f901e639a80cd00ba000c6c8873918722c646488ed11b3200646bd8005013a013c098800d801a356202ec0031b220f741ef82fd1b25014e00c8d7b00de0ff45d0401980f2346400c844f019500660018d911b2e031400c8c9100a6029458c86f101ee02ac02e8d9306fa0bf42018d9b027a35640a0813b027e36646b988ff1b1e11c4217825304960cac6ce860501fe141c21f405d80ba02ac0018d910032324458c86f11d22271c01a40ab800a34e4057805c803301e468c80031b2200fc03483dd080a10646c98d9b06d611bc00c81dd01ca0f1c0558e91027a05046ac89c71b3102ae1b580051a7200ec3c887b113ca0e546c285cf03b2054c0558d8c803301e468c803f00d210146c9846f000636441b5805908320f7400280191a7103160018d91019a1bc458c80c51921033626980031b2239a4748809d00ce364a062c4d300f234640018d91000a34e401f894307ba101420c8d931b3601641b5809d08de077400cc441139e35cc03680b1003101e60028d3900f2056c04fc0d5000d01e60028d3901aa324404c80051a72000c6c8803b000e159c03c89190322036a03cc007013e001469c80031b2200ec1a2844100f21f44033409f8006001469c813b1ae6044c003815b013e0f7417e8918813f00140018d39027635cc089800702b632446c8803b01b61104067408f938e135439187a30e89000e0028d39018a3464001808f1b2603346cb8007013e04546bd82f319220e840c286f1027a35640988034819b10245b940c58096) (ReplayFast.packedGroup 6 0x464549401789420034220801700ba356200bcbe517c6007c68c800f192202640028d39005a00dc5938d730e36044c59f4015801a000c6ca80051a722f8c5f280151b2e2dc400b8d59003e346400c83451b32110403380370e3635cc7398042803f1164025804e802f017400640159b36003c648800d07e22974028800f1922366c1f880051a7200b405281c500bd003e007800d000e35ec0028d39080a250c009c09f1a31003e00680071af6159c6fe400d800e35ec09e8d93000e35ec6ac800d09aa00d2006c00d000636546c980130e361ea41a6800f1b3214246b98007027635ea009cd59000a2c9c69c400f800e02d2006c0051a72356405780031b2a364c23a80071af611040068d97001e36442238d191ca224640478d990abe128a007cd59001a365c22080071af610243c4400d8882000c6ca80071af611142218d191b22012c3eb89cf021a35cc0028d39015e001c6bd80031b2a003438d8e7301f6142401a400d800a34e40578d9301ae001e00b80131b2e001c05485531a3200546c8801f08821f5c08681570e7200340098d97000e346400a8d91003e11043eb804b01060c6c00780031b2a2f941ba802b076214ac0bf401f802a3644007801f1ab200843b1800d801e004c0038d191b2600344a183a0801b000c6ca836f18723b440098d970152001469c850d001a2c8464840218026005c6cb85530152001469c873902ae043c0f5401f8026005c6cb85530152008400f8eb30e7207ba00fc0051a7202bc00a8d91001e007c00b4021800a34e405780151b22004c00b8d970aa602a40018d9508ee12543da8eb3164e271c26987d91b25007e59389c709a63c0c6c94015801e004c0038d19002e365c2a980031b2a002c010400f802e004c6cb85530006365400a8d93001e36440058405192100561ee8015001e364200ac0031b2a0dbc00b80131b2e154c05484770886002c2488c910f6a0034768850c801f0f7400980071a32005c6cb85530152103c00787390f6a00bc0ab4013800636540028d390082364401d8013002a0f7420a83fd1922364c050805f1872060200ac0411b22005c0018d95000a34e40148015003e346422389c1008a1c042998eb30159007e020801f1b26008c7288918803f00a400980031b2a005c23b807117c62f9400f84df00ce356470e80550e160284648803f01c1008e00980051a7201046c8803b0006365401981811da230e402940158052005400980031b2a01046c8836d000a34e401d801708ee008c68c80491b2600cc0c080471da230e43d4842b0712014e02f8b51001a3242024c0031b2a11dc0028d3917c62f9400f84d309be019c6ac871b061a1ea42a8860f0855008e1b6844713822954215401f87a60dfc00f80230092013c22d86bb0246088c356807e809f012424f808108622c32024c45d02e6020a023c0130006365400b847700e201640198ee6805300540018d95008236441b68017000a34e46b98509064e1cbc0b881f7088e0e2468c8b550043250c6484015800a34e40208d910076005c0018d95004235cc058810f0a1200540634021808236440018d95000a34e45f18be5094a15440228d19005202840538c911b1a00fc37f89cd045a0082014c029009101162238742805312942b085510026001469c80411b2200ec0018d95002e11dc0388be3015e23cc0148771021a346426984d51b260f4c011801f06fe088c04082bb00fd00ce04d80a11a323944648402182463b8200ac729064d004e00a8c9100261054269800d0372364a006c0170a62001402784d50019005604580051a7201046c8803b002e00841ee805f0de20ff46c98131002a3562010c05b0026134c0208d9100062f8c5f2802107de24646cd83d90b5a1dec2d88d9d012a0814129824d1b1e02346c540218082004c269808b000a34e46c8803b002e017c37b85950066364c1e9837f008a00840ac810d004e06da022c49f05ce13f2019c08b0006365423b87ad0b3e192c6ce862f114500560018d9502862d6401940138116001469c80411b2200ec0018d95008a35640098c91008e014c6c989190029014e26f83d914ba0fbc0a48d9b1b1e16b41298d9c808f001469c80411b2200ec0018d95002e11dc1ee805f0de239a43a283fd1b25004e20a80451ab2001469c8013008a35640018d95002e11dc0028d39094a050c2a88d73021e0632022c091000636540208d9106da001469c803b002e11dc03880af164e145c38d87a9008a324405b8d1900a6011c6c64053807e05ac0018d9503b236140b78d8b044a23d410684410bf610b2023c0031b2a09146c780470aa21de2022ce1d0dee01da020c017000a34e402b8d5900a62c9c70e86f700820f34648404180ae35640028d39002e014c5938eb30e720104030808b02ae154402283dd0006365405b8ebf1a31018600b80571ab2014c0028d39015e01141ee80031b2a11dc0388be317ca1dc44e5809b0142363468c8c91007e116421886ff038d014e26984d500a5015e1a7805703d5017626f8b7080af32440028d3900063654230801680a72dc46c9404580ae35cc0a18017000a34e46ac8045192200b4050805f0de23a440988052808b10240018d95008a02ec68c845901722974156849c80af005c0018d95000a34e42848b55069e3242029cb271b26134c5b84041800a)))) (q (q (ReplayFast.packedGroup 5 0x4c31f831502fa059c0d18011029a051400785e30ad23bfc0044015871a2bca007c00f1195004e56d867f15a100460a2837a801f1b1c467400d8d520652005c6a51a8900160128065000a002c5be8848801700340058161115d002e26782cf066e19a434a84f509f219fc00280250a4a003c2d4860d0576004400580d9067e04245cf82d10a86222c44885d31a95003e26782cf066e19ac27a84ef004e2e7c136800f10a622d44608635030e063c36f88da801f133c0138005173e0b3c27a80d9066e1a5427c84ef03ca003c36388e2801f078c57983bf0bae09b406181c30c6a35440c38ae70d8e0f2446f400b8016217a006c00d15b6003c475400d801a004416783370d2a13d427c84ef00261104250401388822bcc08583ad0026238446d825b077e034c1ec8dde8027110424582730716034c6f14011859e0cdc335819e801b215c56d800d11d60034007c027004a1b1c169400d800a11040428005004e13d406c8075000221943638005004e13d40ce400b804a002a002c011001a0b3c19b869509f2001418d8269004a0b3c0078069003a07045724005804a149c1678011001a13e40028567066e07a434a8173137a04e418f86c280230b3c0be8167062a0d04293810d0aa218f42f1814d028a28e41bd81b1063e26bc22e849b15e607a43328401066e004435d80bd187e2f04596803102bd004605e825e801f009416786b2801b009c04b4007928605d2002c2cf066e19a427c867f004a0014003804d067d001e16783370cde07d2002c2cf066e19bc53b82cf02fa001419b84f909ea06ec27783d9004a0424003888b004e17fa003c0f501fa375c1f48cb6800b13e477f84f9000e0bcc002400b90e20b444494005859e13e44a1832309de009419b84f503760f640028af2800f250c293830f0f5e04ec09b4005867e0424064400380160f740028d39001e3244016800d000e35ec0018d9500e20ff420183f71b2e366c6c880a51632110c1b689990de21bec2c486530c1636141a184330bf636340438141027e36640978d8e8017003c64880071af600446c8800b07da0692005c00b000a34e40078c91005a00340338e1d0dee018a005c00b1b2e001c039400b800636540088d91001e32441f68b1900161bc437985510ca600f4507840b1b3100460068375083e001469c800f192200b400680171b2e0294008812900cd0046008800d002a2b9c2f785028023005c006801b002e001c6bd80051a72004c27380110a4a00340038d7b17c62f94025845f06f2049c5f2807f075605fa008c0171b2e003400a80111b3a0dd40018d9507a61d9c2b284e709de00ac1d68adb0326) (ReplayFast.packedGroup 3 0xbc401380130682036400d8d49003a350400f800b0ab6159c1ec8d470306350c23d8059004231a477081e703c207540008d3d1a6a02fc001401f8046009200ec4f5004e03641788013155213e4277801b1a922b9c6a1801d0016007c014401d89ea0bc4009802701b20d042a88567069e2e746988c690002026c2c289008037006c6a08ae71a860074014c5e518d1006e00d802587b2350a009c53b004e081c060852702ce0c540998145002605f2011c3df15e500861f18af2803f0f9c579401d87d22bca00dc3e115e500662c38100802f08ec0be401385e2133a007c61d0a4a003a008c013058d003e0098e228013)) (q (ReplayFast.packedGroup 2 0x261178b05002a0222001c003004e00045cf84f5000a17cc27c8aa905e2004c0038039001a060c00786430ace0eb411780191a9e35340498d3e800f08bc0c788568007009c27c84f505e2036429380170011000627c84f505e2009c000852702ce0c54003853902fa0a5c11d8010800313bc27c84f51552) (q (ReplayFast.packedGroup 1 0xc0008a9b0da6000e2538001899e009c00984f509f2000400285cd0be62e7c0018267000e0022001c02700022e7c27a80050be6173427c80130006) (ReplayFast.packedGroup 0 0x1602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33818 : (runProg 6 (evenMask 217) (s33818,get4 s33818 0) p33818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h108 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z5541 u127 127),Z1038,Z1038⟩,⟨Z1851,Z6472,Z1851,Z1851⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4819 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z5730,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u79 Z628 79),Z4962,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1484,(R (R Z5867 u120 120) u127 127),Z1484,Z1484⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6909,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3375⟩,⟨⟨(R u65 Z854 65),(R Z5370 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z6204,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7467,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5577,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1874,Z6548,Z1874,Z1874⟩,Z2825⟩,⟨⟨(R u7 Z339 7),(R (R Z4843 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1340,(R Z5782 u127 127),Z1340,Z1340⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6821,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3071⟩,⟨⟨Z684,Z5208,Z684,Z684⟩,⟨Z1555,Z5996,Z1555,Z1555⟩,⟨(R u126 Z2384 126),Z6977,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨(R u84 Z904 84),Z5423,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z6272,Z1743,Z1743⟩,⟨Z2619,Z7605,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4743 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5643,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6628,Z1924,Z1924⟩,Z2851⟩,⟨⟨Z440,(R (R (R Z4873 u12 12) u76 76) u120 120),Z440,Z440⟩,⟨Z1387,(R (R Z5815 u120 120) u127 127),Z1387,Z1387⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6860,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5257 u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨(R Z2423 u15 15),Z7129,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3489⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5473,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1779,Z6342,Z1779,Z1779⟩,⟨Z2660,Z7749,Z2660,Z2660⟩,Z3712⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4795 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1206,Z5683,Z1206,Z1206⟩,⟨Z1971,Z6713,Z1971,Z1971⟩,(R u121 Z2949 121)⟩,⟨⟨Z509,(R (R (R Z4895 u12 12) u76 76) u120 120),Z509,Z509⟩,⟨Z1421,(R Z5844 u120 120),Z1421,Z1421⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,Z3321⟩,⟨⟨(R u79 Z787 79),Z5303,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1655 u128 128),Z6128,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u108 Z2491 108),Z7262,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3548⟩,⟨⟨(R u84 Z1012 84),Z5513,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨Z2683,Z7809,Z2683,Z2683⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1049,(R Z5548 u120 120),Z1049,Z1049⟩,⟨(R u108 Z1855 108),Z6492,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2766⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1280 121),(R Z5740 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,Z6798,Z2041,Z2041⟩,(R u57 Z3020 57)⟩,⟨⟨(R u79 Z641 79),Z4971,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1530 126),(R Z5871 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,Z3382⟩,⟨⟨Z869,(R Z5400 u120 120),Z869,Z869⟩,⟨Z1723,Z6224,Z1723,Z1723⟩,⟨Z2576,Z7558,Z2576,Z2576⟩,Z3611⟩⟩,⟨⟨⟨Z35,Z4377,Z35,Z35⟩,⟨Z1110,(R Z5583 u127 127),Z1110,Z1110⟩,⟨Z1888,Z6568,Z1888,Z1888⟩,Z2829⟩,⟨⟨(R u7 Z343 7),(R (R Z4852 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1349,Z5790,Z1349,Z1349⟩,⟨(R u57 Z2089 57),Z6828,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z693,(R Z5219 u120 120),Z693,Z693⟩,⟨Z1562,Z6012,Z1562,Z1562⟩,⟨(R u126 Z2391 126),Z7029,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩,⟨⟨Z910,(R Z5430 u127 127),Z910,Z910⟩,⟨Z1755,Z6292,Z1755,Z1755⟩,⟨Z2634,Z7649,Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z5648,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6648,Z1937,Z1937⟩,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩,⟨⟨Z472,(R (R Z4879 u12 12) u76 76),Z472,Z472⟩,⟨Z1391,(R Z5822 u127 127),Z1391,Z1391⟩,⟨(R u108 Z2166 108),Z6864,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5267 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u64 Z1615 64),Z6072,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u79 Z2431 79),Z7135,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3501⟩,⟨⟨(R u84 Z1000 84),Z5484,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1789,Z6356,Z1789,Z1789⟩,⟨Z2664,Z7761,Z2664,Z2664⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4800 u12 12) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5693,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨Z1975,Z6738,Z1975,Z1975⟩,(R u121 Z2954 121)⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4900 u12 12) u76 76) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1429 84),(R Z5850 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2270 108),Z6889,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3325⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5308,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨(R Z2504 u128 128),Z7273,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3564⟩,⟨⟨(R u84 Z1016 84),Z5521,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,Z6420,Z1828,Z1828⟩,⟨(R Z2691 u20 20),Z7825,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1074 u69 69),Z5559,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1860,Z6508,Z1860,Z1860⟩,Z2771⟩,⟨⟨(R u7 Z312 7),(R (R Z4832 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5748,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2052,Z6808,Z2052,Z2052⟩,(R u57 Z3032 57)⟩,⟨⟨Z654,(R Z4990 u127 127),Z654,Z654⟩,⟨(R u126 Z1539 126),Z5964,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R Z887 u20 20),(R Z5412 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1730,Z6240,Z1730,Z1730⟩,⟨Z2589,Z7589,Z2589,Z2589⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5592,Z1119,Z1119⟩,⟨Z1897,Z6584,Z1897,Z1897⟩,Z2833⟩,⟨⟨(R u1 Z392 1),(R (R Z4862 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R Z5795 u127 127),Z1361,Z1361⟩,⟨(R u121 Z2117 121),Z6846,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3198 126)⟩,⟨⟨Z700,Z5227,Z700,Z700⟩,⟨(R Z1576 u15 15),Z6028,(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,Z3451⟩,⟨⟨(R Z938 u20 20),Z5436,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1761,Z6308,Z1761,Z1761⟩,⟨Z2647,Z7687,Z2647,Z2647⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4780 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5652 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6668,Z1957,Z1957⟩,Z2885⟩,⟨⟨Z485,(R (R Z4883 u12 12) u76 76),Z485,Z485⟩,⟨Z1395,Z5828,Z1395,Z1395⟩,⟨Z2187,Z6869,Z2187,Z2187⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z758,Z5277,Z758,Z758⟩,⟨(R Z1627 u30 30),Z6092,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2454,Z7156,Z2454,Z2454⟩,Z3517⟩,⟨⟨(R u84 Z1004 84),Z5495,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,Z6372,Z1805,Z1805⟩,⟨Z2668,Z7769,Z2668,Z2668⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4808 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5699 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1986 7),Z6752,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2958 121)⟩,⟨⟨Z605,Z4924,Z605,Z605⟩,⟨(R u84 Z1438 84),Z5855,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2276 108),Z6893,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3351⟩,⟨⟨(R u1 Z823 1),(R Z5312 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1677 1),Z6172,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),Z7305,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3575⟩,⟨⟨(R u84 Z1020 84),Z5530,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,Z6440,Z1837,Z1837⟩,(R u84 Z2702 84),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4003 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z5564,Z1079,Z1079⟩,⟨(R u108 Z1864 108),Z6528,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z4838 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1336,Z5768,Z1336,Z1336⟩,⟨Z2056,Z6813,Z2056,Z2056⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5031,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5980,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2347,Z6961,Z2347,Z2347⟩,Z3422⟩,⟨⟨(R u84 Z894 84),Z5418,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1738,Z6256,Z1738,Z1738⟩,⟨Z2610,Z7594,Z2610,Z2610⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4699 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R Z5631 u127 127),Z1125,Z1125⟩,⟨(R (R Z1919 u69 69) u103 103),Z6608,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2840⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R Z5806 u127 127),Z1375,Z1375⟩,⟨(R u121 Z2125 121),Z6854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z704,Z5242,Z704,Z704⟩,⟨Z1580,Z6040,Z1580,Z1580⟩,⟨Z2412,Z7097,Z2412,Z2412⟩,Z3471⟩,⟨⟨Z943,(R Z5442 u127 127),Z943,Z943⟩,⟨Z1765,Z6324,Z1765,Z1765⟩,⟨Z2656,Z7741,Z2656,Z2656⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4786 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,(R Z5669 u120 120),Z1196,Z1196⟩,⟨Z1963,Z6688,Z1963,Z1963⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z489 u76 76),(R (R Z4890 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5833,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2220 108),Z6877,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3317⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z5293,(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1640,Z6112,Z1640,Z1640⟩,⟨Z2482,Z7217,Z2482,Z2482⟩,Z3531⟩,⟨⟨(R u84 Z1008 84),(R Z5503 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6392,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2674,Z7780,Z2674,Z2674⟩,Z3763⟩⟩,⟨⟨⟨Z269,(R (R (R Z4812 u12 12) u76 76) u127 127),Z269,Z269⟩,⟨(R u121 Z1265 121),(R Z5705 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z620 u15 15),Z4952,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5862 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2285 108),Z6898,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3357⟩,⟨⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7395,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3586⟩,⟨⟨Z1025,Z5537,Z1025,Z1025⟩,⟨Z1847,Z6456,Z1847,Z1847⟩,(R Z2713 u120 120),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,Z5542,Z1044,Z1044⟩,⟨(R u108 Z1852 108),Z6476,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2748⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4820 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R Z5731 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2035,Z6777,Z2035,Z2035⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u79 Z629 79),(R Z4963 u120 120),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1495,(R Z5868 u127 127),Z1495,Z1495⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6911,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3376⟩,⟨⟨(R u65 Z856 65),(R Z5372 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z6208,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7480,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4367 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5578 u120 120),Z1103,Z1103⟩,⟨Z1876,Z6552,Z1876,Z1876⟩,Z2826⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5786 u120 120),Z1341,Z1341⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6822,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u108 Z3105 108)⟩,⟨⟨Z686,Z5209,Z686,Z686⟩,⟨Z1557,Z6000,Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z7011,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩,⟨⟨(R u84 Z905 84),Z5426,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,Z6276,Z1746,Z1746⟩,⟨Z2620,Z7607,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4744 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5644 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z6632,Z1925,Z1925⟩,(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,⟨⟨Z459,(R (R Z4874 u12 12) u76 76),Z459,Z459⟩,⟨Z1388,Z5817,Z1388,Z1388⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6861,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5260,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1611,Z6060,Z1611,Z1611⟩,⟨(R Z2425 u15 15),Z7130,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3495⟩,⟨⟨(R u84 Z997 84),Z5481,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1782,Z6344,Z1782,Z1782⟩,⟨Z2661,Z7753,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4796 u12 12) u76 76) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1207 u20 20),(R Z5686 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1972,Z6714,Z1972,Z1972⟩,(R u121 Z2950 121)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u84 Z1422 84),(R Z5846 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2232,Z6886,Z2232,Z2232⟩,Z3322⟩,⟨⟨(R u79 Z788 79),(R Z5304 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1656 u128 128),Z6136,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2493 108),Z7265,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3550⟩,⟨⟨(R u84 Z1013 84),Z5517,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R Z2688 u20 20),Z7810,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5550 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1856,Z6496,Z1856,Z1856⟩,Z2767⟩,⟨⟨(R u7 Z305 7),(R (R Z4826 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1282,Z5741,Z1282,Z1282⟩,⟨Z2042,Z6799,Z2042,Z2042⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z650 u69 69),Z4975,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1533 126),(R (R Z5872 u120 120) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6932,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z873,(R Z5402 u127 127),Z873,Z873⟩,⟨Z1724,Z6228,Z1724,Z1724⟩,⟨(R (R Z2581 u54 54) u58 58),Z7568,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4389,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5584 u120 120),Z1114,Z1114⟩,⟨Z1893,Z6572,Z1893,Z1893⟩,Z2830⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1351,Z5791,Z1351,Z1351⟩,⟨(R u57 Z2095 57),Z6840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z695,(R Z5221 u127 127),Z695,Z695⟩,⟨Z1564,Z6020,Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z7034,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨Z915,Z5431,Z915,Z915⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,⟨Z2642,Z7650,Z2642,Z2642⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4774 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5649 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z6652,Z1951,Z1951⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩,⟨⟨Z473,(R (R (R Z4880 u12 12) u76 76) u120 120),Z473,Z473⟩,⟨Z1392,Z5824,Z1392,Z1392⟩,⟨(R u108 Z2175 108),Z6866,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5270,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u64 Z1616 64),Z6076,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u79 Z2434 79),Z7143,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3503⟩,⟨⟨(R u84 Z1001 84),(R Z5485 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z6360,Z1790,Z1790⟩,⟨Z2665,Z7766,Z2665,Z2665⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4801 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5695 u120 120),Z1235,Z1235⟩,⟨Z1976,Z6746,Z1976,Z1976⟩,(R u121 Z2955 121)⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1431 84),(R (R Z5851 u120 120) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2271 108),Z6890,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3326⟩,⟨⟨Z811,(R Z5309 u127 127),Z811,Z811⟩,⟨(R u1 Z1663 1),Z6152,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7278,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩,⟨⟨(R u84 Z1017 84),Z5522,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z6424,Z1830,Z1830⟩,⟨Z2694,Z7840,Z2694,Z2694⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3975 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5561,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u108 Z1861 108),Z6512,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z313 7),(R (R Z4833 u12 12) u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5750 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,Z6810,Z2053,Z2053⟩,(R u57 Z3034 57)⟩,⟨⟨Z657,Z4996,Z657,Z657⟩,⟨(R u126 Z1541 126),Z5968,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,Z6941,Z2342,Z2342⟩,Z3412⟩,⟨⟨(R Z888 u20 20),Z5413,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1734,Z6244,Z1734,Z1734⟩,⟨Z2596,Z7590,Z2596,Z2596⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4457 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z5593,Z1121,Z1121⟩,⟨Z1902,Z6592,Z1902,Z1902⟩,Z2836⟩,⟨⟨(R u1 Z398 1),(R (R Z4863 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,Z5796,Z1363,Z1363⟩,⟨(R u121 Z2119 121),Z6847,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3199 126)⟩,⟨⟨Z701,Z5231,Z701,Z701⟩,⟨(R Z1577 u15 15),Z6030,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2402,Z7076,Z2402,Z2402⟩,Z3458⟩,⟨⟨(R Z940 u20 20),Z5437,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1762,Z6312,Z1762,Z1762⟩,⟨Z2649,Z7707,Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z5656,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,Z6672,Z1959,Z1959⟩,(R u64 Z2887 64)⟩,⟨⟨Z486,(R (R (R Z4886 u12 12) u76 76) u120 120),Z486,Z486⟩,⟨Z1398,(R Z5829 u120 120),Z1398,Z1398⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z774,Z5278,Z774,Z774⟩,⟨Z1634,Z6100,Z1634,Z1634⟩,⟨Z2463,Z7158,Z2463,Z2463⟩,Z3519⟩,⟨⟨(R u84 Z1005 84),Z5499,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6376,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2669,Z7771,Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨Z247,(R (R Z4809 u12 12) u76 76),Z247,Z247⟩,⟨(R u57 Z1248 57),Z5700,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1987 7),Z6756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z606,Z4928,Z606,Z606⟩,⟨(R Z1443 u76 76),(R Z5859 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2279 108),Z6894,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3352⟩,⟨⟨(R u65 Z840 65),Z5314,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1678 1),Z6176,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z7322,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3581⟩,⟨⟨(R u84 Z1021 84),(R Z5531 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1844 u44 44),Z6444,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u84 Z2707 84),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4197,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5565 u127 127),Z1082,Z1082⟩,⟨Z1867,Z6532,Z1867,Z1867⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4839 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1337,(R Z5771 u120 120),Z1337,Z1337⟩,⟨Z2067,Z6815,Z2067,Z2067⟩,(R u121 Z3058 121)⟩,⟨⟨Z679,(R Z5035 u127 127),Z679,Z679⟩,⟨(R u126 Z1546 126),Z5984,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),Z6963,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨Z899,Z5419,Z899,Z899⟩,⟨Z1739,Z6260,Z1739,Z1739⟩,⟨Z2611,Z7595,Z2611,Z2611⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4738 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R Z5635 u120 120),Z1126,Z1126⟩,⟨(R (R Z1920 u69 69) u103 103),Z6612,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2842⟩,⟨⟨(R u65 Z422 65),(R (R Z4868 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5807,Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5243,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u79 Z1582 79),Z6044,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2413,Z7110,Z2413,Z2413⟩,Z3472⟩,⟨⟨(R u84 Z945 84),Z5456,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z6328,Z1770,Z1770⟩,⟨Z2657,Z7743,Z2657,Z2657⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R (R Z4787 u12 12) u76 76),Z141,Z141⟩,⟨Z1197,Z5673,Z1197,Z1197⟩,⟨Z1965,Z6704,Z1965,Z1965⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1416 u20 20),(R Z5834 u127 127),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u108 Z2222 108),Z6881,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3318⟩,⟨⟨(R Z782 u15 15),Z5294,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1646,Z6116,Z1646,Z1646⟩,⟨(R u108 Z2485 108),Z7224,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3545⟩,⟨⟨(R u84 Z1009 84),Z5504,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6396,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2677,Z7789,Z2677,Z2677⟩,Z3775⟩⟩,⟨⟨⟨Z270,(R (R Z4813 u12 12) u76 76),Z270,Z270⟩,⟨(R u121 Z1268 121),(R (R Z5706 u120 120) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z6762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z621 u15 15),Z4953,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5863 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2289 108),Z6899,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3359⟩,⟨⟨(R u65 Z849 65),Z5348,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7413,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨Z1027,Z5538,Z1027,Z1027⟩,⟨Z1848,Z6460,Z1848,Z1848⟩,Z2719,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R u108 Z1853 108),Z6484,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2761⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4822 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z5736,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6780,Z2036,Z2036⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z631,(R Z4965 u127 127),Z631,Z631⟩,⟨Z1496,(R Z5869 u120 120),Z1496,Z1496⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6912,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3378⟩,⟨⟨Z859,(R Z5379 u120 120),Z859,Z859⟩,⟨Z1706,Z6212,Z1706,Z1706⟩,⟨Z2556,Z7491,Z2556,Z2556⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4369,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z5580 u127 127),Z1105,Z1105⟩,⟨Z1879,Z6560,Z1879,Z1879⟩,Z2827⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1346,(R (R Z5787 u120 120) u127 127),Z1346,Z1346⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6824,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u108 Z3117 108)⟩,⟨⟨Z689,Z5214,Z689,Z689⟩,⟨Z1558,Z6004,Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z7014,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3441⟩,⟨⟨(R u84 Z906 84),Z5427,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1753,Z6284,Z1753,Z1753⟩,⟨Z2623,Z7613,Z2623,Z2623⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5646 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z6636,Z1928,Z1928⟩,(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1389,Z5818,Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),Z6862,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5265 u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1612,Z6064,Z1612,Z1612⟩,⟨(R Z2427 u15 15),Z7132,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3498⟩,⟨⟨(R u84 Z998 84),Z5482,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z6348,Z1787,Z1787⟩,⟨Z2662,Z7756,Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4798 u12 12) u76 76) u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1208 u20 20),(R Z5690 u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1973,Z6715,Z1973,Z1973⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z4898 u12 12) u76 76) u120 120),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u84 Z1425 84),(R Z5847 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,Z6887,Z2241,Z2241⟩,Z3323⟩,⟨⟨(R u79 Z794 79),(R Z5306 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1657 u128 128),Z6140,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2495,Z7266,Z2495,Z2495⟩,Z3551⟩,⟨⟨(R u84 Z1014 84),(R Z5518 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,Z6412,Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z7811,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5551,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1857,Z6500,Z1857,Z1857⟩,Z2769⟩,⟨⟨(R u7 Z306 7),(R (R Z4828 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,(R Z5744 u120 120),Z1288,Z1288⟩,⟨Z2044,Z6801,Z2044,Z2044⟩,(R u57 Z3029 57)⟩,⟨⟨Z652,(R Z4978 u127 127),Z652,Z652⟩,⟨(R u126 Z1535 126),Z5956,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6933,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z881,Z5404,Z881,Z881⟩,⟨Z1726,Z6232,Z1726,Z1726⟩,⟨(R (R Z2582 u54 54) u58 58),Z7578,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4405,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,(R (R Z5585 u120 120) u127 127),Z1116,Z1116⟩,⟨Z1894,Z6576,Z1894,Z1894⟩,Z2831⟩,⟨⟨Z387,(R (R Z4857 u12 12) u76 76),Z387,Z387⟩,⟨Z1355,Z5792,Z1355,Z1355⟩,⟨(R u121 Z2112 121),Z6841,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z696,Z5222,Z696,Z696⟩,⟨Z1566,Z6022,Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z7055,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3447⟩,⟨⟨Z917,Z5432,Z917,Z917⟩,⟨Z1759,Z6300,Z1759,Z1759⟩,⟨Z2645,Z7662,Z2645,Z2645⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4775 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5650 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,Z6656,Z1953,Z1953⟩,(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨⟨Z476,(R (R Z4881 u12 12) u76 76),Z476,Z476⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨(R u108 Z2177 108),Z6867,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5274 u120 120),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1623,Z6080,Z1623,Z1623⟩,⟨(R u79 Z2440 79),Z7147,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3505⟩,⟨⟨(R u84 Z1002 84),(R Z5487 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,Z6364,Z1791,Z1791⟩,⟨Z2666,Z7767,Z2666,Z2666⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5696,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1981 7),Z6749,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1433,(R Z5852 u127 127),Z1433,Z1433⟩,⟨(R u108 Z2273 108),Z6891,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3327⟩,⟨⟨(R u1 Z814 1),(R Z5310 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z6160,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z7290,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩,⟨⟨(R u84 Z1018 84),Z5525,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z6428,Z1831,Z1831⟩,⟨Z2700,Z7852,Z2700,Z2700⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3997 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5562,Z1076,Z1076⟩,⟨(R u108 Z1862 108),Z6516,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1322,(R (R Z5751 u120 120) u127 127),Z1322,Z1322⟩,⟨Z2054,Z6811,Z2054,Z2054⟩,(R u121 Z3046 121)⟩,⟨⟨Z663,(R Z5001 u127 127),Z663,Z663⟩,⟨(R u126 Z1542 126),Z5972,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2344,Z6943,Z2344,Z2344⟩,Z3413⟩,⟨⟨(R u84 Z891 84),(R Z5414 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1735,Z6248,Z1735,Z1735⟩,⟨Z2607,Z7591,Z2607,Z2607⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4467 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1123,Z5628,Z1123,Z1123⟩,⟨Z1903,Z6596,Z1903,Z1903⟩,Z2837⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5797,Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z6849,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z702,Z5235,Z702,Z702⟩,⟨(R Z1578 u15 15),Z6032,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2404,Z7085,Z2404,Z2404⟩,Z3469⟩,⟨⟨(R Z941 u20 20),Z5439,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1763,Z6316,Z1763,Z1763⟩,⟨Z2651,Z7724,Z2651,Z2651⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4782 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R Z5660 u120 120),Z1182,Z1182⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,Z2888⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1401,(R Z5831 u127 127),Z1401,Z1401⟩,⟨Z2207,Z6875,Z2207,Z2207⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5284 u127 127),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1637,Z6104,Z1637,Z1637⟩,⟨(R u64 Z2464 64),Z7165,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3521⟩,⟨⟨(R u84 Z1006 84),(R Z5500 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6380,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2671,Z7774,Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨Z267,(R (R (R Z4810 u12 12) u76 76) u120 120),Z267,Z267⟩,⟨(R u57 Z1250 57),(R Z5701 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2960 121)⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1447,(R Z5860 u120 120),Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6895,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3353⟩,⟨⟨(R u65 Z843 65),Z5323,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z7375,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3583⟩,⟨⟨(R u84 Z1022 84),Z5533,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1845,Z6448,Z1845,Z1845⟩,(R u84 Z2708 84),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4201,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5571 u127 127),Z1088,Z1088⟩,⟨Z1871,Z6536,Z1871,Z1871⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4841 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1338,(R Z5773 u127 127),Z1338,Z1338⟩,⟨(R (R Z2077 u103 103) u120 120),Z6816,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u121 Z3060 121)⟩,⟨⟨Z680,(R Z5048 u120 120),Z680,Z680⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6966,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u84 Z901 84),Z5420,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1740,Z6264,Z1740,Z1740⟩,⟨Z2612,Z7596,Z2612,Z2612⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4739 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z5637 u127 127),Z1127,Z1127⟩,⟨(R (R Z1921 u69 69) u103 103),Z6620,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2848⟩,⟨⟨(R u65 Z427 65),(R (R Z4869 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5810 u127 127),Z1384,Z1384⟩,⟨Z2136,Z6857,Z2136,Z2136⟩,(R u64 Z3219 64)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5246 u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1585 79),Z6048,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2415,Z7118,Z2415,Z2415⟩,Z3473⟩,⟨⟨(R u84 Z947 84),Z5459,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,Z6332,Z1771,Z1771⟩,⟨Z2658,Z7746,Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4791 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1203 u20 20),(R Z5677 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1966,Z6708,Z1966,Z1966⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z492 u76 76),(R (R Z4892 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5836 u120 120) u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2223 108),Z6883,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3319⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5299,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1649,Z6120,Z1649,Z1649⟩,⟨(R u108 Z2487 108),Z7254,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3546⟩,⟨⟨(R u84 Z1010 84),(R Z5505 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,Z6400,Z1818,Z1818⟩,⟨Z2678,Z7798,Z2678,Z2678⟩,Z3776⟩⟩,⟨⟨⟨Z293,(R (R Z4816 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 Z1270 121),(R Z5707 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R Z623 u15 15),Z4958,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5865 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6900,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3372⟩,⟨⟨(R u65 Z851 65),(R Z5360 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6196,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7463,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩,⟨⟨Z1032,(R Z5539 u120 120),Z1032,Z1032⟩,⟨(R u108 Z1849 108),Z6464,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2735,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,Z5546,Z1047,Z1047⟩,⟨Z1854,Z6488,Z1854,Z1854⟩,Z2764⟩,⟨⟨(R u7 Z302 7),(R (R Z4824 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,Z6791,Z2038,Z2038⟩,(R u57 Z3019 57)⟩,⟨⟨Z635,Z4968,Z635,Z635⟩,⟨Z1498,(R (R Z5870 u120 120) u127 127),Z1498,Z1498⟩,⟨Z2295,Z6915,Z2295,Z2295⟩,Z3380⟩,⟨⟨Z864,(R Z5381 u127 127),Z864,Z864⟩,⟨Z1712,Z6216,Z1712,Z1712⟩,⟨Z2560,Z7541,Z2560,Z2560⟩,Z3610⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4371,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,(R Z5581 u120 120),Z1108,Z1108⟩,⟨Z1885,Z6564,Z1885,Z1885⟩,Z2828⟩,⟨⟨(R u7 Z342 7),(R (R Z4849 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1347,(R Z5788 u127 127),Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z6827,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3119 u128 128)⟩,⟨⟨Z692,Z5218,Z692,Z692⟩,⟨Z1560,Z6008,Z1560,Z1560⟩,⟨(R u126 Z2390 126),Z7017,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨Z908,(R Z5428 u120 120),Z908,Z908⟩,⟨Z1754,Z6288,Z1754,Z1754⟩,⟨Z2632,Z7630,Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4749 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5647 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6644,Z1931,Z1931⟩,(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,⟨⟨(R Z462 u12 12),(R (R Z4876 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,(R Z5820 u120 120),Z1390,Z1390⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6863,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5266,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1614,Z6068,Z1614,Z1614⟩,⟨Z2428,Z7134,Z2428,Z2428⟩,Z3500⟩,⟨⟨(R u84 Z999 84),Z5483,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,Z6352,Z1788,Z1788⟩,⟨Z2663,Z7757,Z2663,Z2663⟩,Z3733⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4799 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),Z5691,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1974,Z6718,Z1974,Z1974⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4899 u12 12) u76 76),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1427,(R Z5849 u127 127),Z1427,Z1427⟩,⟨(R u108 Z2269 108),Z6888,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3324⟩,⟨⟨Z800,(R Z5307 u120 120),Z800,Z800⟩,⟨(R Z1658 u128 128),Z6144,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u108 Z2498 108),Z7267,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3563⟩,⟨⟨(R u84 Z1015 84),(R Z5520 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1825,Z6416,Z1825,Z1825⟩,⟨(R Z2690 u20 20),Z7816,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5558 u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u108 Z1859 108),Z6504,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2770⟩,⟨⟨(R u7 Z309 7),(R (R Z4829 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1302,Z5745,Z1302,Z1302⟩,⟨Z2047,Z6806,Z2047,Z2047⟩,(R u57 Z3031 57)⟩,⟨⟨Z653,Z4983,Z653,Z653⟩,⟨(R u126 Z1536 126),Z5960,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,Z3386⟩,⟨⟨Z882,Z5408,Z882,Z882⟩,⟨Z1729,Z6236,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),Z7588,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4453,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z5586 u127 127),Z1118,Z1118⟩,⟨Z1895,Z6580,Z1895,Z1895⟩,Z2832⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5793 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6843,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z699,Z5224,Z699,Z699⟩,⟨(R Z1574 u15 15),Z6024,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2396,Z7069,Z2396,Z2396⟩,Z3449⟩,⟨⟨Z935,Z5435,Z935,Z935⟩,⟨Z1760,Z6304,Z1760,Z1760⟩,⟨Z2646,Z7685,Z2646,Z2646⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4778 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z5651 u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z6664,Z1954,Z1954⟩,Z2884⟩,⟨⟨Z483,(R (R (R Z4882 u12 12) u76 76) u127 127),Z483,Z483⟩,⟨Z1394,(R Z5827 u127 127),Z1394,Z1394⟩,⟨Z2180,Z6868,Z2180,Z2180⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u79 Z754 79),(R Z5276 u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u64 Z1626 64),Z6084,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2448 u103 103) u127 127),Z7151,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3506⟩,⟨⟨(R u84 Z1003 84),Z5490,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1794,Z6368,Z1794,Z1794⟩,⟨Z2667,Z7768,Z2667,Z2667⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4804 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z5698,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1984 7),Z6751,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z599,(R (R (R Z4903 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z5854 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2274 108),Z6892,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3337⟩,⟨⟨(R u1 Z817 1),(R (R Z5311 u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6168,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z7294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R u84 Z1019 84),(R Z5529 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,(R u84 Z2701 84),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3999 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5563 u120 120),Z1077,Z1077⟩,⟨Z1863,Z6524,Z1863,Z1863⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1328,(R Z5752 u127 127),Z1328,Z1328⟩,⟨Z2055,Z6812,Z2055,Z2055⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5010,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5976,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2346,Z6944,Z2346,Z2346⟩,Z3415⟩,⟨⟨(R u84 Z892 84),(R (R Z5416 u120 120) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1736,Z6252,Z1736,Z1736⟩,⟨Z2608,Z7592,Z2608,Z2608⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R Z5629 u120 120),Z1124,Z1124⟩,⟨Z1914,Z6600,Z1914,Z1914⟩,Z2839⟩,⟨⟨(R u65 Z418 65),(R (R Z4866 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z5799 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6851,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z703,Z5239,Z703,Z703⟩,⟨(R Z1579 u15 15),Z6036,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2407,Z7087,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R Z942 u20 20),Z5441,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,Z6320,Z1764,Z1764⟩,⟨Z2655,Z7738,Z2655,Z2655⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,Z5661,Z1191,Z1191⟩,⟨Z1962,Z6684,Z1962,Z1962⟩,Z2897⟩,⟨⟨(R Z488 u76 76),(R (R Z4889 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1407,(R Z5832 u120 120),Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z6876,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5288,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1638,Z6108,Z1638,Z1638⟩,⟨(R u64 Z2474 64),Z7176,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3524⟩,⟨⟨(R u84 Z1007 84),(R Z5502 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u67 67),Z6384,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2672,Z7777,Z2672,Z2672⟩,Z3757⟩⟩,⟨⟨⟨Z268,(R (R Z4811 u12 12) u76 76),Z268,Z268⟩,⟨(R u57 Z1254 57),(R Z5704 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1992 7),Z6759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z618,(R Z4934 u120 120),Z618,Z618⟩,⟨Z1461,(R (R Z5861 u120 120) u127 127),Z1461,Z1461⟩,⟨(R u108 Z2282 108),Z6896,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3355⟩,⟨⟨(R u65 Z845 65),Z5332,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7387,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3585⟩,⟨⟨Z1023,Z5534,Z1023,Z1023⟩,⟨(R u108 Z1846 108),Z6452,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u84 Z2712 84),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5575,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,Z6544,Z1873,Z1873⟩,(R Z2821 u120 120)⟩,⟨⟨(R u7 Z338 7),(R (R Z4842 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1339,(R Z5780 u120 120),Z1339,Z1339⟩,⟨(R (R Z2078 u72 72) u103 103),Z6817,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z3069 u127 127)⟩,⟨⟨Z683,(R Z5050 u127 127),Z683,Z683⟩,⟨Z1554,Z5992,Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6974,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u84 Z903 84),Z5422,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,Z6268,Z1741,Z1741⟩,⟨Z2613,Z7602,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z5639,Z1128,Z1128⟩,⟨(R (R Z1923 u69 69) u103 103),Z6622,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2850⟩,⟨⟨(R u65 Z430 65),(R (R Z4871 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5813 u127 127),Z1385,Z1385⟩,⟨Z2145,Z6858,Z2145,Z2145⟩,(R u64 Z3220 64)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5255 u120 120),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6052,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2418,Z7120,Z2418,Z2418⟩,Z3475⟩,⟨⟨(R u84 Z952 84),(R Z5463 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,Z6340,Z1773,Z1773⟩,⟨Z2659,Z7747,Z2659,Z2659⟩,Z3710⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4794 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1205 u20 20),(R Z5679 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1969,Z6712,Z1969,Z1969⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z493,(R (R (R Z4893 u12 12) u76 76) u127 127),Z493,Z493⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5842 u127 127),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u108 Z2224 108),Z6884,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3320⟩,⟨⟨(R Z784 u12 12),Z5301,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1654 u128 128),Z6124,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2489,Z7256,Z2489,Z2489⟩,Z3547⟩,⟨⟨(R u84 Z1011 84),(R (R Z5507 u120 120) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1819,Z6404,Z1819,Z1819⟩,⟨Z2680,Z7801,Z2680,Z2680⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4817 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),(R Z5714 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z6764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z625 u15 15),Z4961,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5866 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6902,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3373⟩,⟨⟨(R u65 Z853 65),(R Z5362 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z6200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7466,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3594⟩,⟨⟨Z1034,Z5540,Z1034,Z1034⟩,⟨Z1850,Z6468,Z1850,Z1850⟩,(R (R Z2741 u54 54) u61 61),Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33818 ok33818)
