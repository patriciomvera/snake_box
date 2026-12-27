import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s19295 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144000075715379228) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 738667311950757900) (lf 35737416605737) (lf 35737416605737)) (lf 16711950549) (lf 3326257)) (node (node (lf 95118293049477) (lf 7822230230848925761582) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622809) (lf 10335813658) (lf 16711622809) (lf 16711622809)) (lf 193522637217884) (lf 3309933)) (node (node (lf 87421711769747) (lf 990890333439754248) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325179) (lf 882808889648119868) (lf 17114325179) (lf 17114325179)) (lf 2023603) (lf 1026927928028200990)) (node (node (lf 99517413531813) (lf 1112510066856788028) (lf 99517413531813) (lf 99517413531813)) (lf 7315497029) (lf 68726792364093) (lf 123158389325896))) (node (node (node (lf 873787397950718084) (lf 6862999535715749363752) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 103916265447573) (lf 693632411162066958) (lf 103916265447573) (lf 103916265447573)) (lf 14832853147) (lf 3309885)) (node (node (lf 3288457225) (lf 9150611976940543574062) (lf 3288457225) (lf 3288457225)) (node (lf 68723570860085) (lf 14764703792) (lf 68723570860085) (lf 68723570860085)) (lf 16443547845) (lf 3449251)) (node (node (lf 33537050976269) (lf 98415686975500) (lf 33537050976269) (lf 33537050976269)) (lf 12953567420) (lf 7852564565) (lf 1135014319756378152)) (node (node (lf 1384489) (lf 78074452492296) (lf 1384489) (lf 1384489)) (lf 6375989263) (lf 1148555360443547838) (lf 1117010368419266646))) (node (node (node (lf 11074183301) (lf 9298275998224501112872) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 738668411596603406) (lf 1564857) (lf 1564857)) (lf 105181121517887267174711324) (lf 3244363)) (node (node (lf 7822122132367603810436) (lf 9371954901322555981888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399665309) (lf 13154238532) (lf 103916399665309) (lf 103916399665309)) (lf 2040037) (lf 878296495538143256)) (node (node (lf 990878240020267148) (lf 1112496870032703508) (lf 990878240020267148) (lf 990878240020267148)) (lf 954875284410613892) (lf 974951) (lf 1116999921649516590)) (node (node (lf 102266259734690) (lf 8191093033839028895752) (lf 102266259734690) (lf 102266259734690)) (lf 46734814781461) (lf 3383707) (lf 1144050657881211000))) (node (node (node (lf 4899151881) (lf 1116987273641525292) (lf 4899151881) (lf 4899151881)) (node (lf 8120639541) (lf 122055723565076) (lf 8120639541) (lf 8120639541)) (lf 53332690034775) (lf 3162463)) (node (node (lf 1261038683667218452) (lf 9372063005305799114848) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9298023808194401632412) (lf 846766893926055972) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110016824868412175078228012) (lf 878300893853155356)) (node (node (lf 999903581552459918) (lf 1466496) (lf 999903581552459918) (lf 999903581552459918)) (lf 876611) (lf 16980599019) (lf 1026927929907249210)) (node (node (lf 12684992677) (lf 84671790792716) (lf 12684992677) (lf 12684992677)) (lf 9003002017000365523092) (lf 3490073) (lf 1134990677303164952)))) (node (node (node (node (lf 548899) (lf 7084324435803647606824) (lf 548899) (lf 548899)) (node (lf 11215908654132681343016) (lf 76973062094860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 123159665344664) (lf 3506485)) (node (node (lf 112161730035853) (lf 8412553062806469427246) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819341499) (lf 11006246948) (lf 12819341499) (lf 12819341499)) (lf 6913040483) (lf 3260783)) (node (node (lf 837756402579759250) (lf 98415418540040) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581121) (lf 1859795) (lf 878296496611885096)) (node (node (lf 6641602578041397330052) (lf 107764153057348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7315496973) (lf 139104664395965) (lf 138551552344136))) (node (node (node (lf 2483134469) (lf 7084387486198430908456) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460773) (lf 103363622961166) (lf 134702859460773) (lf 134702859460773)) (lf 16846119067) (lf 3440961)) (node (node (lf 10403094675) (lf 9298023803242437673012) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 1048624) (lf 68723839311925) (lf 68723839311925)) (lf 1099004218327990436) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 16577052686) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 565315) (lf 16712114405) (lf 878307491996762156)) (node (node (lf 10920724719606218145800) (lf 84671522357256) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1695887) (lf 70927023841345) (lf 1035951072684589152))) (node (node (node (lf 1006706695) (lf 7084360466799689891884) (lf 1006706695) (lf 1006706695)) (node (lf 1564851) (lf 8191246159524894654478) (lf 1564851) (lf 1564851)) (lf 139103322218709) (lf 3375445)) (node (node (lf 7822230220957885309060) (lf 9372062987713613070400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139100906021021) (lf 13288439878) (lf 139100906021021) (lf 139100906021021)) (lf 136354878750888) (lf 878307490654584856)) (node (node (lf 52228882915343) (lf 16577151002) (lf 52228882915343) (lf 52228882915343)) (lf 56630687899719) (lf 2023655) (lf 878307492533633076)) (node (node (lf 128655344124066) (lf 999873890375565320) (lf 128655344124066) (lf 128655344124066)) (lf 12544308438262509879316) (lf 3260685) (lf 9297861658262689251352))) (node (node (node (lf 756688309476966532) (lf 9150539918246993887276) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825541145) (lf 7231862348601457147924) (lf 3825541145) (lf 3825541145)) (lf 105785658228184424664186958) (lf 3342687)) (node (node (lf 84122774184073) (lf 806221308240166920) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 846766897147379748) (lf 4362592303) (lf 4362592303)) (lf 13503516619794991923246) (lf 1008913529384468508)) (node (node (lf 1351717) (lf 882803944261713956) (lf 1351717) (lf 1351717)) (lf 1679555) (lf 17114816731) (lf 107215269199936)) (node (node (lf 103365704188044) (lf 103363488743436) (lf 103365704188044) (lf 103365704188044)) (lf 12618104422856248573974) (lf 3277083) (lf 6346436651858344083484)))) (node (node (node (node (lf 1335429) (lf 9150359772062875484200) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 5682263785514463297550) (lf 1532083) (lf 1532083)) (lf 1794139) (lf 3424567)) (node (node (lf 81605370723245044522893318) (lf 9150449847353957941294) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819325083) (lf 120957285662756) (lf 12819325083) (lf 12819325083)) (lf 59930162520133) (lf 3482023)) (node (node (lf 981886983952621714) (lf 806234502648332300) (lf 981886983952621714) (lf 981886983952621714)) (lf 96718788228421268288241712) (lf 2007157) (lf 107213658587176)) (node (node (lf 8412526040113556504708) (lf 12013387884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832738501) (lf 1139548161054572732) (lf 1008922877850550356))) (node (node (node (lf 4630814725) (lf 8486367057400671240232) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759956) (lf 122055320911886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 68725718605853) (lf 3227973)) (node (node (lf 46731190542357) (lf 1144016568389795898) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810909) (lf 122058407919676) (lf 68723570810909) (lf 68723570810909)) (lf 13208400242012120989734) (lf 3539325)) (node (node (lf 121506572230805) (lf 882803942785318926) (lf 121506572230805) (lf 121506572230805)) (lf 1728707) (lf 16980549845) (lf 1135014320024813612)) (node (node (lf 12416524425) (lf 107761266884616) (lf 12416524425) (lf 12416524425)) (lf 1843407) (lf 70926889590881) (lf 1035953271707844708))) (node (node (node (lf 10134560903) (lf 864785691287486508) (lf 10134560903) (lf 10134560903)) (node (lf 1564823) (lf 7231817312605183361044) (lf 1564823) (lf 1564823)) (lf 139103053717661) (lf 3539285)) (node (node (lf 10268893331) (lf 1117015860944044104) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472877) (lf 14764851292) (lf 139101174472877) (lf 139101174472877)) (lf 2056427) (lf 1026927927625547800)) (node (node (lf 105014032031887) (lf 12617932860) (lf 105014032031887) (lf 105014032031887)) (lf 963883583311200390) (lf 1693419988264583224) (lf 1026927929504596020)) (node (node (lf 59926672416805) (lf 8191237149027105013768) (lf 59926672416805) (lf 59926672416805)) (lf 14295916741) (lf 3211535) (lf 9371702677753190219800))) (node (node (node (lf 92369178402950) (lf 9298167914032467279916) (lf 92369178402950) (lf 92369178402950)) (node (lf 12416622761) (lf 90170288537626) (lf 12416622761) (lf 12416622761)) (lf 140202833862815) (lf 3457381)) (node (node (lf 10268876937) (lf 9127780360) (lf 10268876937) (lf 10268876937)) (node (lf 8523341883) (lf 882808885621522480) (lf 8523341883) (lf 8523341883)) (lf 811091) (lf 1144021518205829148)) (node (node (lf 55528894308389) (lf 98417297588260) (lf 55528894308389) (lf 55528894308389)) (lf 1794255) (lf 2072701) (lf 1026927930309902400)) (node (node (lf 11745419407) (lf 122055186694156) (lf 11745419407) (lf 11745419407)) (lf 14430036119) (lf 3490079) (lf 7084306414808068325404)))) (node (node (node (node (lf 1597575) (lf 7084333443002902364200) (lf 1597575) (lf 1597575)) (node (lf 33538661720085) (lf 7305577264003856629774) (lf 33538661720085) (lf 33538661720085)) (lf 6376087579) (lf 3391803)) (node (node (lf 113261375897743) (lf 8412670156396781273134) (lf 113261375897743) (lf 113261375897743)) (node (lf 35738222026797) (lf 11006902308) (lf 35738222026797) (lf 35738222026797)) (lf 13134604253569890156580) (lf 3252619)) (node (node (lf 51129237069845) (lf 990890333708189708) (lf 51129237069845) (lf 51129237069845)) (lf 11806492703664571351088) (lf 8121131061) (lf 1026927928699289640)) (node (node (lf 6912548903) (lf 76974940848136) (lf 6912548903) (lf 6912548903)) (lf 6375989319) (lf 70927023726655) (lf 1135023667417153620))) (node (node (node (lf 13221568645) (lf 1116985074618269736) (lf 13221568645) (lf 13221568645)) (node (lf 466967) (lf 6936714440123032567822) (lf 466967) (lf 466967)) (lf 105181121531399715726983244) (lf 3162439)) (node (node (lf 99516339658901) (lf 1144019866924679232) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115557187757) (lf 108864805060676) (lf 106115557187757) (lf 106115557187757)) (lf 1892581) (lf 107215269134347)) (node (node (lf 103914386137229) (lf 98415821193230) (lf 103914386137229) (lf 103914386137229)) (lf 97926090784102505085681668) (lf 16443416757) (lf 107214061240366)) (node (node (lf 15772016813) (lf 9127690248) (lf 15772016813) (lf 15772016813)) (lf 14430150867) (lf 14167680482238421270592) (lf 1117019164512288870))) (node (node (node (lf 11208351879) (lf 9150449846254446313516) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 103364025614356) (lf 1515577) (lf 1515577)) (lf 9298167940976811278492) (lf 3195229)) (node (node (lf 10671546503) (lf 1135043453861691464) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971869) (lf 14899216478) (lf 139100905971869) (lf 139100905971869)) (lf 13429788191944845590604) (lf 878288799225069596)) (node (node (lf 122608365592719) (lf 1466476) (lf 122608365592719) (lf 122608365592719)) (lf 180324806459400) (lf 8523849851) (lf 878307492936286266)) (node (node (lf 33538124849165) (lf 78074720927756) (lf 33538124849165) (lf 33538124849165)) (lf 14832803989) (lf 3375385) (lf 9371720692151699734552))) (node (node (node (lf 221195) (lf 9298276000423524368428) (lf 221195) (lf 221195)) (node (lf 12953526425) (lf 120956614574106) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 3178861)) (node (node (lf 32437673631771) (lf 846775145363636232) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 120953527566384) (lf 12953575583) (lf 12953575583)) (lf 2007251) (lf 107212987498526)) (node (node (lf 88255274414894044227608610) (lf 882808885621522483) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1925339) (lf 70926889558109) (lf 1135014321366990912)) (node (node (lf 3288719405) (lf 738667307924226060) (lf 3288719405) (lf 3288719405)) (lf 14430150809) (lf 3375401) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 548869) (lf 6346436652957855711262) (lf 548869) (lf 548869)) (node (lf 3288703017) (lf 846753699786522636) (lf 3288703017) (lf 3288703017)) (lf 15101239449) (lf 3375413)) (node (node (lf 94568470126724) (lf 8412526041208705155118) (lf 94568470126724) (lf 94568470126724)) (node (lf 1531963) (lf 990876586591256602) (lf 1531963) (lf 1531963)) (lf 15101321437) (lf 3342701)) (node (node (lf 102815008792731) (lf 999897532694511624) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 8117459212916736180292) (lf 12819226783) (lf 12819226783)) (lf 2056419) (lf 1116999920575774750)) (node (node (lf 125905692598437) (lf 103366106398780) (lf 125905692598437) (lf 125905692598437)) (lf 5167947789) (lf 114852675792889672658419772) (lf 125357412614216))) (node (node (node (lf 1089541) (lf 7084360464600666636328) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 7305604285601620901902) (lf 101716973625493) (lf 101716973625493)) (lf 16846151899) (lf 3326269)) (node (node (lf 3288440841) (lf 9298185929530488422446) (lf 3288440841) (lf 3288440841)) (node (lf 68723570860061) (lf 14898937904) (lf 68723570860061) (lf 68723570860061)) (lf 16443547813) (lf 3473785)) (node (node (lf 51129237020685) (lf 9529876494) (lf 51129237020685) (lf 51129237020685)) (lf 12953567416) (lf 7852564533) (lf 1144021519011135528)) (node (node (lf 26940786647049) (lf 639585917098639368) (lf 26940786647049) (lf 26940786647049)) (lf 7449731087) (lf 140204243140798) (lf 1135024766928781398))) (node (node (node (lf 13221666949) (lf 9372080988917983051816) (lf 13221666949) (lf 13221666949)) (node (lf 1515687) (lf 999877188910448654) (lf 1515687) (lf 1515687)) (lf 105181121531399715324264476) (lf 3260747)) (node (node (lf 7822230220957885309074) (lf 9298185939426093072448) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 139100906021045) (lf 13154385988) (lf 139100906021045) (lf 139100906021045)) (lf 1876137) (lf 878297595049787416)) (node (node (lf 990895282651873428) (lf 98416223682580) (lf 990895282651873428) (lf 990895282651873428)) (lf 1026932878448541828) (lf 974935) (lf 1135014320159031342)) (node (node (lf 128654538801314) (lf 882780298319101960) (lf 128654538801314) (lf 128654538801314)) (lf 51132995510293) (lf 3178765) (lf 1144052856904466556))) (node (node (node (lf 4899282953) (lf 1135001672419442732) (lf 4899282953) (lf 4899282953)) (node (lf 4362543145) (lf 9932996628) (lf 4362543145) (lf 4362543145)) (lf 69825498701911) (lf 3211615)) (node (node (lf 10330428896601853558792) (lf 9372081019704308629600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9298010295745849426076) (lf 882795691481890852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788191944442740780) (lf 878304192388087836)) (node (node (lf 999903581552427150) (lf 2023552) (lf 999903581552427150) (lf 999903581552427150)) (lf 876635) (lf 16980599003) (lf 1116999922454822970)) (node (node (lf 11611185293) (lf 7231817308207136849932) (lf 11611185293) (lf 11611185293)) (lf 1761367) (lf 3522841) (lf 1143997876692123672)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711499716657192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 434227) (lf 7231970430594467725324) (lf 434227) (lf 434227)) (lf 136353804877976) (lf 3522869)) (node (node (lf 918828892453707908) (lf 864786790799114286) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685107355) (lf 103365099356196) (lf 12685107355) (lf 12685107355)) (lf 15772475619) (lf 3285391)) (node (node (lf 981871590655615122) (lf 806222408020246540) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222010417) (lf 1859763) (lf 878297596123529256)) (node (node (lf 8412526040113757855906) (lf 108863664685126) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1679557) (lf 139105000128732) (lf 139646433034251))) (node (node (node (lf 4630618117) (lf 9297996775047603634216) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460757) (lf 107761669537806) (lf 134702859460757) (lf 134702859460757)) (lf 9224371956933029675162) (lf 3522881)) (node (node (lf 14161240211) (lf 1144013269854912564) (lf 14161240211) (lf 14161240211)) (node (lf 35738221912093) (lf 107764756545596) (lf 35738221912093) (lf 35738221912093)) (lf 1892455) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 806234502782550030) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 581699) (lf 16712114389) (lf 107213927022636)) (node (node (lf 11342766217) (lf 90169080578056) (lf 11342766217) (lf 11342766217)) (lf 14966972615) (lf 70927023808609) (lf 1117015865977405536))) (node (node (node (lf 4764803079) (lf 9297969755648862617644) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 78072708431886) (lf 1466535) (lf 1466535)) (lf 123709890928797) (lf 3391829)) (node (node (lf 2080579607) (lf 9372081002112122585152) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 13288603718) (lf 106115557138605) (lf 106115557138605)) (lf 1925227) (lf 107212584845336)) (node (node (lf 10551960982613777367054) (lf 12013830180) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 56629748359175) (lf 2023639) (lf 107214463893556)) (node (node (lf 1417261) (lf 74774038839304) (lf 1417261) (lf 1417261)) (lf 12544308434414017740820) (lf 3293453) (lf 6346436649659320827928))) (node (node (node (lf 83572078723204) (lf 9371900847131911159852) (lf 83572078723204) (lf 83572078723204)) (node (lf 8120639529) (lf 7231970434992514236436) (lf 8120639529) (lf 8120639529)) (lf 105785658228184424664121374) (lf 3490145)) (node (node (lf 10268893333) (lf 806222407751811080) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 8117450188125295378468) (lf 4362592287) (lf 4362592287)) (lf 13503584176538449985582) (lf 1026927927893983260)) (node (node (lf 55528894275619) (lf 891811143516471332) (lf 55528894275619) (lf 55528894275619)) (lf 1794253) (lf 17114816699) (lf 954870336271843392)) (node (node (lf 1433647) (lf 107761535320076) (lf 1433647) (lf 1433647)) (lf 14430134471) (lf 3326235) (lf 6420223628153316507676)))) (node (node (node (node (lf 1597573) (lf 9371720700947792756776) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 81373390077966) (lf 1466531) (lf 1466531)) (lf 6376104027) (lf 3506487)) (node (node (lf 96217938911367) (lf 9298023799943902789678) (lf 96217938911367) (lf 96217938911367)) (node (lf 9224227824150620029082) (lf 122056797306916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930162520101) (lf 3359091)) (node (node (lf 1286173) (lf 98415686320140) (lf 1286173) (lf 1286173)) (lf 11806492703664705601592) (lf 8389599349) (lf 954870334661230632)) (node (node (lf 8412526040113757855876) (lf 16576790636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13758931085) (lf 139104597278908) (lf 1026937276360065108))) (node (node (node (lf 9463472261) (lf 9150449844055423057960) (lf 9463472261) (lf 9463472261)) (node (lf 9002839869819446395028) (lf 9530343438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332555767837) (lf 3260741)) (node (node (lf 46732801155093) (lf 9298185936127558189114) (lf 46732801155093) (lf 46732801155093)) (node (lf 95509714830349899919622172) (lf 12617351228) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15504007367) (lf 3383707)) (node (node (lf 103914386186381) (lf 990890333842407438) (lf 103914386186381) (lf 103914386186381)) (lf 1859779) (lf 16980549813) (lf 1144021519279570988)) (node (node (lf 828755251310133384) (lf 108860778528776) (lf 828755251310133384) (lf 828755251310133384)) (lf 1843405) (lf 70926889590849) (lf 1117018065000661092))) (node (node (node (lf 11208302727) (lf 7822284272944942678060) (lf 11208302727) (lf 11208302727)) (node (lf 2023615) (lf 7305604288900155785236) (lf 2023615) (lf 2023615)) (lf 9298167940976811344076) (lf 3359063)) (node (node (lf 10671562903) (lf 1144037459110920264) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472861) (lf 14764998748) (lf 139101174472861) (lf 139101174472861)) (lf 68726792478821) (lf 1116999920173121560)) (node (node (lf 122606218076303) (lf 13154803780) (lf 122606218076303) (lf 122606218076303)) (lf 1035941177349128326) (lf 1693423836756623416) (lf 1116999922052169780)) (node (node (lf 33538393350157) (lf 8191246156226359771144) (lf 33538393350157) (lf 33538393350157)) (lf 121510330785989) (lf 3293455) (lf 7084324427007554584600))) (node (node (node (lf 92369178402948) (lf 9371954890327439704108) (lf 92369178402948) (lf 92369178402948)) (node (lf 12416622745) (lf 10335158298) (lf 12416622745) (lf 12416622745)) (lf 140202699579551) (lf 3539301)) (node (node (lf 12416393365) (lf 16577003528) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 103361341259824) (lf 4228243487) (lf 4228243487)) (lf 111830139851395718072385586) (lf 878294296917508126)) (node (node (lf 55528894341157) (lf 107764152565808) (lf 55528894341157) (lf 55528894341157)) (lf 1925327) (lf 70926889607277) (lf 1035935129564659776)) (node (node (lf 12819226767) (lf 9396125708) (lf 12819226767) (lf 12819226767)) (lf 9076798001593970114710) (lf 3227941) (lf 756690504137375772)))) (node (node (node (node (lf 1335443) (lf 9150368779262130241576) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 8191020979543525720078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967087323) (lf 3440955)) (node (node (lf 927837191354310790) (lf 9150539919346505515054) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35738222026781) (lf 12616958000) (lf 35738222026781) (lf 35738222026781)) (lf 15369789637) (lf 3375481)) (node (node (lf 33537051025421) (lf 999897532962947084) (lf 33537051025421) (lf 33537051025421)) (lf 106115624304824) (lf 8389566565) (lf 1035935127954047016)) (node (node (lf 6912598055) (lf 630578717843881992) (lf 6912598055) (lf 6912598055)) (lf 7449731143) (lf 70927023595583) (lf 1144030866671910996))) (node (node (node (lf 10000375941) (lf 1134999473396187176) (lf 10000375941) (lf 10000375941)) (node (lf 516119) (lf 7231862345302922264590) (lf 516119) (lf 516119)) (lf 105180088500219139439820828) (lf 3457353)) (node (node (lf 117110136316053) (lf 9371900858127027437632) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115557187741) (lf 120959433146436) (lf 106115557187741) (lf 106115557187741)) (lf 15504023721) (lf 878287699444989976)) (node (node (lf 121506572181645) (lf 12013699092) (lf 121506572181645) (lf 121506572181645)) (lf 97926681079912863791333380) (lf 9298276040562678857908) (lf 954870335063883822)) (node (node (lf 12550774947) (lf 9127706632) (lf 12550774947) (lf 12550774947)) (lf 14698586323) (lf 3326211) (lf 1135033563021803622))) (node (node (node (lf 13355835527) (lf 9298023798844391161900) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 107762072190996) (lf 4362543157) (lf 4362543157)) (lf 9298154428528259072156) (lf 3277149)) (node (node (lf 14429708439) (lf 1144050653250650184) (lf 14429708439) (lf 14429708439)) (node (lf 139100905906333) (lf 901228) (lf 139100905906333) (lf 139100905906333)) (lf 13429788191944845590572) (lf 878294296783290396)) (node (node (lf 855771350710796430) (lf 2023532) (lf 855771350710796430) (lf 855771350710796430)) (lf 630851) (lf 8389615675) (lf 107214866546746)) (node (node (lf 59927477723173) (lf 81373255860236) (lf 59927477723173) (lf 59927477723173)) (lf 16443416773) (lf 3408153) (lf 864774696171208728))) (node (node (node (lf 1155085) (lf 9372062976718496792620) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 122056126218266) (lf 16711688377) (lf 16711688377)) (lf 9371950412022486253726) (lf 3195245)) (node (node (lf 32437673615379) (lf 882803942382665736) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114341567) (lf 120953661784112) (lf 17114341567) (lf 17114341567)) (lf 2007219) (lf 954870333990141982)) (node (node (lf 88255274378863047984037892) (lf 882808893070671932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1053962173398220994) (lf 70926889492573) (lf 1144021520621748288)) (node (node (lf 35737416622121) (lf 6936714439023520940044) (lf 35737416622121) (lf 35737416622121)) (lf 16711950551) (lf 3457321) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 286731) (lf 1144001175227007006) (lf 286731) (lf 286731)) (node (lf 4362477613) (lf 882782497342357516) (lf 4362477613) (lf 4362477613)) (lf 16711852185) (lf 3391797)) (node (node (lf 112160656171140) (lf 7084387489496965791790) (lf 112160656171140) (lf 112160656171140)) (node (lf 11585104751533025091634) (lf 7231970438291049119770) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1843423) (lf 3162479)) (node (node (lf 120407194837147) (lf 98415418376200) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 891820485607211076) (lf 17114325167) (lf 17114325167)) (lf 2056403) (lf 1135014319085289502)) (node (node (lf 99517413499013) (lf 990899682174271556) (lf 99517413499013) (lf 99517413499013)) (lf 7315628109) (lf 114852675792889672658288700) (lf 126456924258376))) (node (node (node (lf 4630585349) (lf 8412526037910170271784) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 90169483231246) (lf 134702591025317) (lf 134702591025317)) (lf 14967070875) (lf 3350935)) (node (node (lf 1812111379) (lf 9371972905825460846638) (lf 1812111379) (lf 1812111379)) (node (lf 35738221977645) (lf 884784) (lf 35738221977645) (lf 35738221977645)) (lf 15369543845) (lf 3506553)) (node (node (lf 51131384569877) (lf 12013649934) (lf 51131384569877) (lf 51131384569877)) (lf 12953551032) (lf 7852433461) (lf 878297596391964716)) (node (node (lf 10920724719606218145828) (lf 81372987424776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1695943) (lf 70927023841401) (lf 1144031966183538774))) (node (node (node (lf 13221798021) (lf 9150368781461153497132) (lf 13221798021) (lf 13221798021)) (node (lf 1515671) (lf 78072573722638) (lf 1515671) (lf 1515671)) (lf 123709890978005) (lf 3293515)) (node (node (lf 7822230218758660702340) (lf 9371972915721065496640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399599773) (lf 120959567364166) (lf 103916399599773) (lf 103916399599773)) (lf 16711983273) (lf 878300893584719896)) (node (node (lf 990895282651824268) (lf 98416223698964) (lf 990895282651824268) (lf 990895282651824268)) (lf 8412670172895966150788) (lf 2040055) (lf 1144021519413788718)) (node (node (lf 128655344124076) (lf 891787497708060680) (lf 128655344124076) (lf 128655344124076)) (lf 12544308438262509879364) (lf 3195149) (lf 6198808653873847435288))) (node (node (node (lf 40134926082057) (lf 1144008871808401452) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362543129) (lf 9933013012) (lf 4362543129) (lf 4362543129)) (lf 53332690001951) (lf 3277151)) (node (node (lf 1261038683667218440) (lf 9372081023002843512934) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9298023808193998979228) (lf 90167201628196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826438291503) (lf 878307490923020316)) (node (node (lf 1351843) (lf 98417296932900) (lf 1351843) (lf 1351843)) (lf 99740291233317385855844362) (lf 16980598971) (lf 1135014320964337722)) (node (node (lf 12684992653) (lf 90169349013516) (lf 12684992653) (lf 12684992653)) (lf 12618104422856248672278) (lf 3162395) (lf 9298275989428408090648)))) (node (node (node (node (lf 1106053) (lf 8264916056523206393896) (lf 1106053) (lf 1106053)) (node (lf 483379) (lf 8117450174931155845132) (lf 483379) (lf 483379)) (lf 136354475983000) (lf 3359031)) (node (node (lf 1171471) (lf 7896071250339426730030) (lf 1171471) (lf 1171471)) (node (lf 16845873339) (lf 107763145932836) (lf 16845873339) (lf 16845873339)) (lf 8634112179769926238370) (lf 3309935)) (node (node (lf 981886983952629915) (lf 12013633548) (lf 981886983952629915) (lf 981886983952629915)) (lf 70922862567473) (lf 1728691) (lf 878300894658461736)) (node (node (lf 8412490009117514285188) (lf 120958292426844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1810637) (lf 139105000128700) (lf 139651063988296))) (node (node (node (lf 2483200005) (lf 864783492264230952) (lf 2483200005) (lf 2483200005)) (node (lf 6936804533563976614036) (lf 108861181181966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810525) (lf 3547567)) (node (node (lf 1220629) (lf 9298185932829023305780) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 108864268189756) (lf 68723839311917) (lf 68723839311917)) (lf 13208400242012121219110) (lf 3391869)) (node (node (lf 86322065875085) (lf 98415820537870) (lf 86322065875085) (lf 86322065875085)) (lf 1614019) (lf 16712114357) (lf 1026927928967725100)) (node (node (lf 12416524453) (lf 9127198728) (lf 12416524453) (lf 12416524453)) (lf 13893165199) (lf 70927023808577) (lf 1135030264486920288))) (node (node (node (lf 4764852231) (lf 7084387488397454164012) (lf 4764852231) (lf 4764852231)) (node (lf 1466519) (lf 78073916391438) (lf 1466519) (lf 1466519)) (lf 139103322218701) (lf 3473749)) (node (node (lf 5838675991) (lf 1144030862041055304) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138589) (lf 122060555403356) (lf 106115557138589) (lf 106115557138589)) (lf 7449976939) (lf 954870333587488792)) (node (node (lf 87421577519247) (lf 1466416) (lf 87421577519247) (lf 87421577519247)) (lf 98530627489893313900199942) (lf 1693423836756623476) (lf 954870335466537012)) (node (node (lf 33538393350181) (lf 74774173057032) (lf 33538393350181) (lf 33538393350181)) (lf 12544308438262509764628) (lf 3326221) (lf 7084306412609045069848))) (node (node (node (lf 92368171745412) (lf 8412724198492798189612) (lf 92368171745412) (lf 92368171745412)) (node (lf 8120639513) (lf 7305793440084505690132) (lf 8120639513) (lf 8120639513)) (lf 140202833862871) (lf 3514795)) (node (node (lf 10268893321) (lf 9127223304) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 882795694166409252) (lf 8523358271) (lf 8523358271)) (lf 958547) (lf 1116999920441557020)) (node (node (lf 29140078370853) (lf 98417297424420) (lf 29140078370853) (lf 29140078370853)) (lf 1925325) (lf 16846119099) (lf 963877535526600768)) (node (node (lf 26941189316623) (lf 108861046964236) (lf 26941189316623) (lf 26941189316623)) (lf 14967038151) (lf 3490077) (lf 6641584557038233780252)))) (node (node (node (node (lf 1204359) (lf 6641611585233067819048) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 6051198666989325418510) (lf 1466515) (lf 1466515)) (lf 8255152219) (lf 3522871)) (node (node (lf 113260302033030) (lf 9371810776238875213870) (lf 113260302033030) (lf 113260302033030)) (node (lf 1548349) (lf 11006738468) (lf 1548349) (lf 1548349)) (lf 59930162274341) (lf 3391859)) (node (node (lf 15944730714125) (lf 882803942651101196) (lf 15944730714125) (lf 15944730714125)) (lf 11806492703664705601584) (lf 8121131109) (lf 963877533915988008)) (node (node (lf 1368103) (lf 12013535340) (lf 1368103) (lf 1368103)) (lf 14832738445) (lf 2089087) (lf 1035944475614822484))) (node (node (node (lf 10000343173) (lf 9298023796645367906344) (lf 10000343173) (lf 10000343173)) (node (lf 9002857884217955877012) (lf 9530359822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 68725987057693) (lf 3293509)) (node (node (lf 46732801187861) (lf 1116998268757803072) (lf 46732801187861) (lf 46732801187861)) (node (lf 95509714830349899516968988) (lf 12617367612) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15503777959) (lf 3178881)) (node (node (lf 121506572230797) (lf 98415821029390) (lf 121506572230797) (lf 121506572230797)) (lf 1613893) (lf 16443547861) (lf 878300895061114926)) (node (node (lf 11745468579) (lf 120955406614536) (lf 11745468579) (lf 11745468579)) (lf 15034073292) (lf 70926889394241) (lf 1135032463510175844))) (node (node (node (lf 13355786375) (lf 8265006130714777223212) (lf 13355786375) (lf 13355786375)) (node (lf 2023575) (lf 90169885884436) (lf 2023575) (lf 2023575)) (lf 8265136760400524181660) (lf 3490135)) (node (node (lf 10268893319) (lf 1144039658134208584) (lf 10268893319) (lf 10268893319)) (node (lf 103915996946589) (lf 14899052638) (lf 103915996946589) (lf 103915996946589)) (lf 68726792429645) (lf 1135014318682636312)) (node (node (lf 122608365592731) (lf 14765416540) (lf 122608365592731) (lf 122608365592731)) (lf 1035945575395639430) (lf 2039993) (lf 1135014320561684532)) (node (node (lf 59927477755949) (lf 891787500392595464) (lf 59927477755949) (lf 59927477755949)) (lf 14832804037) (lf 3326223) (lf 9150359763266782461976))) (node (node (node (lf 106507) (lf 9150611975841031946284) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 107762474844186) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161194702) (lf 3359079)) (node (node (lf 12416393353) (lf 806234502379896840) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 990899676335603760) (lf 12953575611) (lf 12953575611)) (lf 2023669) (lf 878300893987373086)) (node (node (lf 55528894275589) (lf 12013371440) (lf 55528894275589) (lf 55528894275589)) (lf 1794243) (lf 68727732019261) (lf 1116999922857476160)) (node (node (lf 104465350049934) (lf 9396142092) (lf 104465350049934) (lf 104465350049934)) (lf 15101255893) (lf 3309861) (lf 6420241642551826022428)))) (node (node (node (node (lf 1597587) (lf 9297942731852075089960) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 84671925010446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853203) (lf 3506491)) (node (node (lf 1006739465) (lf 9298113871936450363438) (lf 1006739465) (lf 1006739465)) (node (lf 68723839311931) (lf 13153894448) (lf 68723839311931) (lf 68723839311931)) (lf 15369789605) (lf 3408249)) (node (node (lf 51129237069837) (lf 98415686811660) (lf 51129237069837) (lf 51129237069837)) (lf 106115624304824) (lf 8389566549) (lf 1116999921246863400)) (node (node (lf 11745435815) (lf 7231754255613330292744) (lf 11745435815) (lf 11745435815)) (lf 5302181903) (lf 140204511772894) (lf 1008923977362178134))) (node (node (node (lf 11074117765) (lf 1144006672785145896) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123072213014) (lf 8117306060842591354894) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 105181121531399715726983196) (lf 3162443)) (node (node (lf 117110136348821) (lf 9150593972437638709312) (lf 117110136348821) (lf 117110136348821)) (node (lf 139101174472891) (lf 122058944790596) (lf 139101174472891) (lf 139101174472891)) (lf 2040039) (lf 878288798956634136)) (node (node (lf 121508719730837) (lf 846775146168942612) (lf 121508719730837) (lf 121508719730837)) (lf 97926681115943859833552900) (lf 991351) (lf 1008913530592428078)) (node (node (lf 15772115117) (lf 9127854088) (lf 15772115117) (lf 15772115117)) (lf 8043744303020015894674) (lf 3514795) (lf 1144040762276560998))) (node (node (node (lf 1122313) (lf 9371810775139363586092) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 108861583835156) (lf 3825639465) (lf 3825639465)) (lf 9298167940976408625308) (lf 3293533)) (node (node (lf 1253401) (lf 1144052852273938504) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697964) (lf 1048684) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13429720636300764741676) (lf 878296495806578716)) (node (node (lf 999886538786652302) (lf 1466478) (lf 999886538786652302) (lf 999886538786652302)) (lf 745549) (lf 8523833403) (lf 954870335869190202)) (node (node (lf 59926403915789) (lf 7231790286609372577804) (lf 59926403915789) (lf 59926403915789)) (lf 14295802005) (lf 3424537) (lf 9298023787849274884120))) (node (node (node (lf 3020136461) (lf 9372080991117006307372) (lf 3020136461) (lf 3020136461)) (node (lf 12416524441) (lf 10335649818) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 3244397)) (node (node (lf 50031738740763) (lf 891787497708085256) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 7305793462074738245692) (lf 12819325103) (lf 12819325103)) (lf 2056439) (lf 963877533244899358)) (node (node (lf 88255274414894044227608580) (lf 882808889044140092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1679437) (lf 70926889492541) (lf 116561319460936)) (node (node (lf 3288719401) (lf 7231862344203410636812) (lf 3288719401) (lf 3288719401)) (lf 15101255833) (lf 3506473) (lf 9298023790048298139676))))) (node (node (node (node (node (lf 286739) (lf 6641602578033813061672) (lf 286739) (lf 286739)) (node (lf 4362477609) (lf 990868890009862156) (lf 4362477609) (lf 4362477609)) (lf 16711950489) (lf 3473717)) (node (node (lf 112161729912964) (lf 7822257252446690033710) (lf 112161729912964) (lf 112161729912964)) (node (lf 94905178124558541550665754) (lf 8117450182627737239578) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843421) (lf 3211631)) (node (node (lf 120407194820755) (lf 98415418392584) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 990899677409542212) (lf 17114325151) (lf 17114325151)) (lf 2056371) (lf 1144021518340046878)) (node (node (lf 125906229502117) (lf 107764152909892) (lf 125906229502117) (lf 125906229502117)) (lf 6241755149) (lf 139105067049149) (lf 136352529055816))) (node (node (node (lf 1409392645) (lf 9297969753449839362088) (lf 1409392645) (lf 1409392645)) (node (lf 103915996881045) (lf 9529851918) (lf 103915996881045) (lf 103915996881045)) (lf 14698569883) (lf 3408193)) (node (node (lf 10134659219) (lf 7822284277342989189172) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 901168) (lf 35738221977629) (lf 35738221977629)) (lf 134705543946405) (lf 3539321)) (node (node (lf 51131384569869) (lf 9530433550) (lf 51131384569869) (lf 51131384569869)) (lf 1597507) (lf 16980582645) (lf 878300894926897196)) (node (node (lf 10920724715757726105608) (lf 7305577260705321746440) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1827023) (lf 70927023841377) (lf 1026943873429831776))) (node (node (node (lf 7231862348606289805445) (lf 6862999537914772619308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2023609) (lf 7231970431693979353102) (lf 2023609) (lf 2023609)) (lf 139103053766813) (lf 3342667)) (node (node (lf 7822230220957683957892) (lf 9298276011418640646208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139100906021037) (lf 122059079008326) (lf 139100906021037) (lf 139100906021037)) (lf 2039977) (lf 878304192119652376)) (node (node (lf 1302559) (lf 12013748250) (lf 1302559) (lf 1302559)) (lf 56630151028807) (lf 2089207) (lf 878304193998700596)) (node (node (lf 128655344107682) (lf 990866690986606600) (lf 128655344107682) (lf 128655344107682)) (lf 12544200348022960848916) (lf 3244301) (lf 702645109585575960))) (node (node (node (lf 92919001325701) (lf 8265096202707324796972) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120705081) (lf 9933160468) (lf 8120705081) (lf 8120705081)) (lf 69825364451359) (lf 3318163)) (node (node (lf 1261038683667202056) (lf 9372081032898448162936) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362592315) (lf 7231970443788607258660) (lf 4362592315) (lf 4362592315)) (lf 13503584176538450182222) (lf 954870333855924252)) (node (node (lf 1859747) (lf 846775147242684452) (lf 1859747) (lf 1859747)) (lf 1695949) (lf 17114816747) (lf 1144021520219095098)) (node (node (lf 103915460010125) (lf 9395634188) (lf 103915460010125) (lf 103915460010125)) (lf 12618104419007622332438) (lf 3195163) (lf 9372080980121890029592)))) (node (node (node (node (lf 1204357) (lf 8412490009113151242280) (lf 1204357) (lf 1204357)) (node (lf 1482931) (lf 990868891083964428) (lf 1482931) (lf 1482931)) (lf 136354475966616) (lf 3408183)) (node (node (lf 3154370575) (lf 8486367060699206123566) (lf 3154370575) (lf 3154370575)) (node (lf 138001394393243) (lf 108862657576996) (lf 138001394393243) (lf 138001394393243)) (lf 1876069) (lf 3342703)) (node (node (lf 981886983818403986) (lf 16577036300) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806208975238779568176) (lf 9224480056518695862450) (lf 878307491728326696)) (node (node (lf 8412526037914533249156) (lf 120958292590684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679501) (lf 139104999932092) (lf 963886881576763476))) (node (node (node (lf 4630683653) (lf 8412580081105698816040) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759972) (lf 120955809267726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332555816989) (lf 3178821)) (node (node (lf 29139004497941) (lf 9298023806540972556346) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311901) (lf 120958896275516) (lf 68723839311901) (lf 68723839311901)) (lf 13208400238163494748198) (lf 3416479)) (node (node (lf 103914386186389) (lf 846775145766289422) (lf 103914386186389) (lf 103914386186389)) (lf 1630403) (lf 16980549861) (lf 1116999921515298860)) (node (node (lf 11342749833) (lf 103363220307976) (lf 11342749833) (lf 11342749833)) (lf 14966972559) (lf 70927023611969) (lf 1144037463741677664))) (node (node (node (lf 9597689991) (lf 9297996777246626889772) (lf 9597689991) (lf 9597689991)) (node (lf 1564839) (lf 84672327663636) (lf 1564839) (lf 1564839)) (lf 139103322218653) (lf 3490133)) (node (node (lf 5838725143) (lf 1144031961552699464) (lf 5838725143) (lf 5838725143)) (node (lf 106115557073053) (lf 14764834908) (lf 106115557073053) (lf 106115557073053)) (lf 1925347) (lf 1008913529116033048)) (node (node (lf 122606218076311) (lf 2023472) (lf 122606218076311) (lf 122606218076311)) (lf 1035945575865442498) (lf 13872528070710259515448) (lf 1008913530995081268)) (node (node (lf 26941055082509) (lf 7305793433487435923464) (lf 26941055082509) (lf 26941055082509)) (lf 14832804051) (lf 3162383) (lf 9297915701458217795608))) (node (node (node (lf 756688309476966532) (lf 9150593961442522431532) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953526453) (lf 8117450179329202356244) (lf 12953526453) (lf 12953526453)) (lf 123710025162911) (lf 3391845)) (node (node (lf 101715094446217) (lf 12013600776) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341791) (lf 990882085223497764) (lf 4228341791) (lf 4228341791)) (lf 1007699) (lf 1135014318951071772)) (node (node (lf 55528357437477) (lf 98417297440804) (lf 55528357437477) (lf 55528357437477)) (lf 1695939) (lf 9372081034554964132026) (lf 1008913531800387648)) (node (node (lf 61026184060943) (lf 120955675049996) (lf 61026184060943) (lf 61026184060943)) (lf 14967038103) (lf 3359007) (lf 6862945485923151052828)))) (node (node (node (node (lf 1335431) (lf 6862972514117985091624) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 7231790287708884205582) (lf 1482805) (lf 1482805)) (lf 6241869851) (lf 3359035)) (node (node (lf 113261375774854) (lf 1144009971320029230) (lf 113261375774854) (lf 113261375774854)) (node (lf 35738222026805) (lf 11006754852) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418382426148) (lf 3539315)) (node (node (lf 33537051025429) (lf 891811141905858572) (lf 33537051025429) (lf 33537051025429)) (lf 11806492703664705568816) (lf 8121131093) (lf 1008913530189774888)) (node (node (lf 3154452519) (lf 5682227753418909384712) (lf 3154452519) (lf 3154452519)) (lf 1695823) (lf 70927023726687) (lf 1117009268907638868))) (node (node (node (lf 11074084997) (lf 9371810772940340330536) (lf 11074084997) (lf 11074084997)) (node (lf 516153) (lf 9530507278) (lf 516153) (lf 516153)) (lf 68725718556701) (lf 3342661)) (node (node (lf 83418980840616371454885892) (lf 1135012667535720512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187765) (lf 12617515068) (lf 106115557187765) (lf 106115557187765)) (lf 1108012517094375590) (lf 3211649)) (node (node (lf 121508719730843) (lf 98415821045774) (lf 121508719730843) (lf 121508719730843)) (lf 55531042054213) (lf 16443547829) (lf 878307492130979886)) (node (node (lf 12550791341) (lf 122054918258696) (lf 12550791341) (lf 12550791341)) (lf 5839167571) (lf 70926620958785) (lf 1144039662764933220))) (node (node (node (lf 10134610055) (lf 8412580083304722071596) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361316282518) (lf 9932505108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298167940976811344028) (lf 3178845)) (node (node (lf 10671546515) (lf 1144040757645852744) (lf 10671546515) (lf 10671546515)) (node (lf 139100905971885) (lf 14899069022) (lf 139100905971885) (lf 139100905971885)) (lf 68726792429613) (lf 1144021517937393688)) (node (node (lf 122606218043535) (lf 16577691740) (lf 122606218043535) (lf 122606218043535)) (lf 40136939708425) (lf 2056315) (lf 1144021519816441908)) (node (node (lf 59926672416781) (lf 5682236762817187397644) (lf 59926672416781) (lf 59926672416781)) (lf 16443482325) (lf 3227925) (lf 9297933715856727310360))) (node (node (node (lf 122891) (lf 9371972904725949218860) (lf 122891) (lf 122891)) (node (lf 12953526441) (lf 108861986488346) (lf 12953526441) (lf 12953526441)) (lf 8265145767599913156766) (lf 3539303)) (node (node (lf 828746454143238280) (lf 98415417884680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 990900775847247920) (lf 12953575599) (lf 12953575599)) (lf 2056437) (lf 878307491057238046)) (node (node (lf 88253503491431971867082756) (lf 12013387824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1925315) (lf 70926889558125) (lf 1135012667535654923)) (node (node (lf 26941189365801) (lf 9396289548) (lf 26941189365801) (lf 26941189365801)) (lf 16711868629) (lf 3326245) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597603) (lf 9371729708147047514152) (lf 1597603) (lf 1597603)) (node (lf 103916265447589) (lf 6051225688587089690638) (lf 103916265447589) (lf 103916265447589)) (lf 16846135515) (lf 3277117)) (node (node (lf 3288457229) (lf 9371900848231422787630) (lf 3288457229) (lf 3288457229)) (node (lf 33539064504349) (lf 13288128560) (lf 33539064504349) (lf 33539064504349)) (lf 125909316706469) (lf 3424633)) (node (node (lf 51131384569883) (lf 98415686828044) (lf 51131384569883) (lf 51131384569883)) (lf 106115624304824) (lf 8389566517) (lf 1134999473395925003)) (node (node (lf 15503581351) (lf 630578722004631560) (lf 15503581351) (lf 15503581351)) (lf 7449862223) (lf 140204511772862) (lf 1026938375871692886))) (node (node (node (lf 13221601413) (lf 9298167911833444024360) (lf 13221601413) (lf 13221601413)) (node (lf 1515699) (lf 738668411462385678) (lf 1515699) (lf 1515699)) (lf 105181121531399715726917660) (lf 3195211)) (node (node (lf 6641530511650192507012) (lf 9298167925027583557696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399665325) (lf 13154222148) (lf 103916399665325) (lf 103916399665325)) (lf 1892521) (lf 878294296514854936)) (node (node (lf 121508719730829) (lf 882803943187972116) (lf 121508719730829) (lf 121508719730829)) (lf 1026937276964839618) (lf 1040503) (lf 1026927929101942830)) (node (node (lf 15772115119) (lf 7305649318299359805448) (lf 15772115119) (lf 15772115119)) (lf 1744981) (lf 3547567) (lf 1135043458626453624))) (node (node (node (lf 2751668233) (lf 1008900880974020652) (lf 2751668233) (lf 2751668233)) (node (lf 3825639449) (lf 120956211920916) (lf 3825639449) (lf 3825639449)) (lf 1826911) (lf 3342685)) (node (node (lf 1261021641035644936) (lf 9298276029010826690656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9298023808194401697948) (lf 1048686) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13429788191944845393964) (lf 878297595318222876)) (node (node (lf 999903581552459926) (lf 2023534) (lf 999903581552459926) (lf 999903581552459926)) (lf 876621) (lf 17114833147) (lf 1008913531397734458)) (node (node (lf 59927477723149) (lf 8117234002149041668108) (lf 59927477723149) (lf 59927477723149)) (lf 16443416725) (lf 3473689) (lf 9371810764144247308312))) (node (node (node (lf 81000834017453136196747268) (lf 7084360467899201519662) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622825) (lf 10335666202) (lf 16711622825) (lf 16711622825)) (lf 70925010329693) (lf 3260781)) (node (node (lf 85232590831888008332066826) (lf 891811141637423112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 8117450201319434911804) (lf 12819325087) (lf 12819325087)) (lf 2023651) (lf 1008913529518686238)) (node (node (lf 99517413499043) (lf 990895284127760444) (lf 99517413499043) (lf 99517413499043)) (lf 6241755205) (lf 70926889361469) (lf 117660831105096)) (node (node (lf 4362477615) (lf 8117306059743079727116) (lf 4362477615) (lf 4362477615)) (lf 16711868569) (lf 3522857) (lf 1134992876326420508))))))
set_option maxRecDepth 524288 in
private def p19295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143a5a0c34d067218e43174b3985fa2ed258fc1af00d11aa601786a89303015403540d9814a046407f40d781ae036401046b3870a15ec27145098a1212a21a2c217175902de016817d016e123c1df83448d5f015401046ad870a15ec26f400b8016191a355c35706711a8601e86a08d53137459b86908d43078c041469787262d0234ac4130c8d129e091802700fd127e24f84a70a1d1a461e1833c89d713340f784ea8d0b0eb402d80948ce301d45c2441f804e107a336c51916a50f9e2a183e68c5b01e45bc45e1822a17821d5c3ab167112b62a084ac895f150425744b18a8212c219cc32906710cf6194833c86770ca419d45538a7a154a2a7c53d0a9d154629e855081ff01e407f421b8416086a048c07701210d36195834c80ff01d403f4625875e26022ffc62d0bfd178e31685e28b771a842dd400b8c4a002a311c6250c4517de31285f68bd718942f545d58c4a175231ec6ab0c79195633686548c9f19b432745ed8cda17b2337c6910ce118ee348863a8ccf1abc34a46618d5e1ab2322c6af0cdd186635786188bdf1acc2f746218cce1882308c6a90c21190e35486848c831aa433044f38d2e13ca1b2c64306c918fe32083648c7b18fc1b246138c8a0d92308c63d06c908f6309823c8b77184411e400b8b76002a587c03906851fc62a387f0869f0cbc1a7459d8a8e16722cfc5470b3d0ef619883bc86830cb41a045a38a8e168a118c20f04612c2e2a48b0a896f152425b4b098a462c221aac32f06a90d461978350891b0ccc246433f865a0cfa1a2c32d06890d0e196834287e7152c1f9468b87522e4a344c32d161d1996275846b0d121a2c332441f80ea04540528b1f00fd06ee00d81bb021d107620f841c86e30d9c1b884548d1b199c3464bc1893612842874bbf8b2e13aa1c8c03907220cb41ea834080a301440298256964f1334275460f966e1372039c033010901c6038800d00e5064e11e84f3164e183a0c5c1930022062a1ddc3bb08552ef60a68256883b10742874bbb8362095a30ac23d0c5a18525d2c4cf17492e46196838b0681260621281531721171635585c492ff25fc4c0825696030cb4022834295ff2bfc2bd8b0096230844588465b8cb61a2c3194b919722042a5dcc58109bd20fe420883f0b56210a5dbc1f304ad0a4e10882ff05252ed61088292976715f42c08ad29763078c5d7c165038d180631286008d2b1a542794bad807604b405480c69757005c0c64ba982222e4600a80948be319b42f8469982a62e422ebc6990bad17962f286a90c5d192e26884cf0a1d176e2ed864a974f00741bd4ba582ce07225d1c03d03c6022a5d0c3330a1d20ae1c78084904f20ac14b8826973f013c04b4b9d88fe10fa5cdc04f1631088e11180c49733078c59e42b38cfe0acc30fc68b0c3d173631285cc972f005c04b46598d5619625cac5310b192e4e0278094972302a4212810a971f0dac1b3854b0a8e11d22f4c68b0bd12e360f08b8b82ca06325c4c6810cb92e1e10a821300412c7658e84de970b0e24013807f163a1372340c6670d012e0e1b9837908ed2c962a38301164916862a385a09703083c05c827304612dfe4f3811d1541191e32383648cf71aac33d4b7d85f60c8a143c20d01f20a1a5bdc20d050d056e122824102b52de620c814901fd2dde1288322963f03fc58f85c296eb1734312863696e703c40354b718166087230bc6b30c2d2dbe08e8a5087cf033c1db83e696db058410e4b6b8a8e11b42d0825107e52da605786938d2608725b3c3cf0a1d2d6e297858a96a714f41308b528ca7130c0c843e58a7a145c1f285510c172d6c32945bf8b7e182a10ec20b04392d962a3855f0b392d8e357864a96c3018c34f4b5f96ba038a5adc6b30d351a7e135853d16b517ee34885fa8c5318a4350869e96bb16f43524235841e08d25adc1a90aa22d662fd86910d452d5e107826f04612d56135853d041614640b68b538aa2086c0b0c6050d3905760ae825102c12d4608c89e08c5716fc3154b4f890e114a2eec6a10bb92d3605680e09697017c0724693969603822edc6af0bb517062e0869309e52d2e2ed86058d5e1812592c56b0b4118362e0860d047919d635986748bb308f459285d88bbf17ec34885de8bc3047452f45bd8b7a17825a4c2110a8e15ac287422f841e08ba119c20f04652d1e2ad8285841a0a124e7c349139d2d1635986528fe3157c2cf459382ca070a116c20f0459163e2c984f70b1d0c963f88823053e20a2190c32504820c825a1c0a902152d0601f8084967f21542d68872967b00f458d4b3b8076021259cc3ed06a12cde33e86318d3218c21f4c54307d12cd61ca803b02760212587c03f161d0d4e1978352966700fc1c9808696630e3c1d2832f00b60d4401083b5010a2c6404a80d702020c0c237c46f02bd2cbe21f85c9165b1a2c32d4b2b86520e0424a8031067517d631a86670be92ca62c084e0964f1abc34a46398d5218e2592c6b30c192c8e0d7806c96430c1c2af8b128b9f1aa42e74b1f8d5217922f3c5e70d56174258ec6810cce172a58dc38f010d17ce34c85f296330ea404b4b1786da0dcc1da4b15847208ec189466b8cda19aa1f2c3b707c92c4e2a384710b412c46180856b05252c3e1c98342961b151c585c19f096d2c2612d820b02e60a9410d44ad891212b22a6c53d0a99) (ReplayFast.packedGroup 6 0x329e34084e0982f079460b4ca58272031a64fc079193d326e2128c9a985b12540e884dc8b1304cc0af441d96a611542c4841c96a711646168456949f10845a945e18bc2293c0918a78949f1784527415780ae055a651c417023a10fa650c01502212966650812702462962650caaf0242297a2f2cbad0bca036264fc4190c21327610a8211021d2ce60e38b3903852e9e0208227174d326e05481109933152c06d8256992f0b7408182e4977f0e7c5df4c3d83be30f2354c3850d5111761c4845c837b0e540de4b5d84da2d720b0c26102c1325628a855083b3075c0ec40ef806a03ba18fc26f063d2f461c08bd08d2300bc348466d841619b2635c26118d530de0f08c3698b70e3c0444be987022fa2605c2611815129e1c384a68c1f0e04307833a96af0e5462d42cd859a2d5a61ac03f18691236267848c980314cc6004c9385ee07d2648c26f0645323e23f846a991b17cc33e84dc99170e342438c2297a307445e844ed871a13b2644c47d18452c8e01b8b2286a30e941a84ba186622e82598c38f010e2f0c0da8b30990f0e1432c867b08760d8c26e44a5894a2c02642c32b08260e643084c83891e0cfa640c03906812fee1ca8bfa98ff00fc1ea8c34979f104c5e745e7814a179a0b0cc6b02c22f8223bc0a902110fbe1f7847698fb156c2c24c7b8a7202ec5e64c798a2a09ac2a74a0984da282263bc3d9046131d620280be98e703340704c7180ca06a2637c197034931b628f821c98d7146410d4c698a6608ba5bdc55b16f5319e18285a28c53144c3144c6584ea08c2631c2750a5a08ba5abc539017a2d5a630c38900fd3096318863e96e70c0c612462d806a2dca2f3c1490c5a179c6154c5f859e0c8262ec30d0afe16e262dc13f011531662c4850e821b108409b810c98af0784629828984ae2edc14481c0982704bc6094c5580b60082629c21f035a0622086c28b0219305e0998c170111022e01e808a98a300f40f380868117079c04543ab865e0eaa627c38f15c13136139822c989703c40384c498a5a2e025d5c00d1755311e1d2805506a531160198b1a97c70e545f14c4384e208b2620c1e10b2530fe09786988ccb025404b814703d6199261ec581099a2c7261dc20d05de1852603c199095f122425741c585160712572c429051e2b92580c38b16012b862428ae0847300cc1d28c07047130e601981e5163530de0b2828b038d13b61d28c14879b120c1da43c78c6a1a0426c4239871e0ed2073c3cd09da0f1a06fc0e70472037a039c38f00e530d61c9834095e72bcc5594bfb826a2fea619c6a70aa130c6078840e985f06945ac8550974f05940c84af3861a2a920c9c48903252ba602d83ad06a12b965d3810e95c30e9c1da434d873a0d32504c5170a9d280e22485310b15213e238884d860e168a425c395027e022a423c53d04da032c2dd44e383a6282226dc4db10b6212c14b884e89b7136c42682a11091136e14e82a9108d034606a80d100410d7e26d835f09c517d619d85f502f927e64fc8a0283b3077c0ee8ae083a7074c57981d915c9074e0e981cf15d128060e68a00985b0f5c20e4c2b809a0e7404849fb83ae07440ea89fa97c314645f04049809a01244e24c298022071a4fcc1db13f1309e0a9868a88bb075c26f43ab80b60eaa22bc45706d611725cfc3a91727013c5cf8b93184b01ac036819d01d9308e1d483b488d7165c2354b1d87122c7403f434d809a0d32610c5810881036620b80d8983f196c2204c1d8bd6197a60dc5c300fd0ce619c865b087530660f2808881df03bc11080be982f0db41b5828b021e006c0e3404b80960d320dec00d002a108409a837b021e06f40454c15890e0ed2609c0a918230a2c087469f8332069a2a6c5150a99158e032869e8ac315842b1837a981f003400b8190981b157c2c54c0b8a32154218fc2cd063d2f0e02d8bc298132aec2bd8abe980f01541a883fd00d5301618287f096bb145c0708b5d0a9d300e1c58b0e98030b645c0429382060a4a226c44d0b1d18a62d982670a9e18a41894b9d88262e725ffc45508ba10442b88bfd8c2219e426f4b8386e62e0c23a83070b3d2f562fd860696872f545a14bfb884211525fcc57108b12fde1b28439965a10e22fbc5f70d052fd620b863c8c8f02943234bf3884a058a5f2c53717c92ed62b28bb497e307442668bed17a1055e0ab809497df108c268837a97db1a043094beb88460dea5f4c031092a0cf25f3c03b025a02125f2c187045d2e4e5c98303173d2f6602a8bd897c700cc09a808497c309842a74bdf87020ce25eec6410cad2f6e22c84550a6215842874bd9865e0eaa5ebc56b0602167a5eac2ff021d2eb60178bac8b0719842c145d38d1a174a5e9c4a5031d2f4624a8bbb899a137220ac41516f506ae0d58bba81db03d40768256979f0e7c3084bcd84e608c25dbc1f1176d2d4e09880a9021d126e1a0834309362d4a5dec24102bd088e079822282a305445de464d8cde19322fcc60d0bf206a2075c0f301d6095a246c16709192f2e0e181c7033a0bf40fa4bc988fe10e258fc037163d2f1e05f853901812f1629b82348193029408a862c8187032400780c2884f109c2874bad86fe2eb25e1c3ad012d260601c8980975b0f0c19c4b8584e214e41184b798066021a2f4c5e906c9191e20c86470bd603fa5a9c3d107b6)) (q (ReplayFast.packedGroup 6 0xcb41b4845907c134d62b78ba099eb0bdc1914b6384d615424fec9fd13d52b8e2f08ae313dd28364f18a0d023227725a8c57b15512b8e5a889da93fb2aec0918a5a932327f404f8a8914ae2a944c88a9c93fb28945138a13145627f4519499183ba2642507cae3154115365078aa0890312042a6433f87160cfa278c6a30d3a19bc5b1849909e20f12571c9ef014626d24ffcae313fd283e04f8a2e93ff283c0e889fe884f33d421484269a670dd40104d1b9a360c8a064c3a101910a1e17782868cd70a8c63e44818d4a19ac24046eb8dd600825accb59034f09ac0cb81a68037006c0e4436786ce0dac23c4d3185f2057a677c11b14e92c1e5838aff15652c1e2bf857d160d042667781089a5f0ddc00f81c89a5b10dc21a87909a570e141c48a0c8357185c2ae40538356014a694c57b1739349e2cb847f11a534961c1833a96db06045b64bb183c62ec41b680869a47159c2ce4b39835e312a076c49501d9015602a862c8b0706740fa417d8a7206420bcc51917c2160c34e400182fa00040bc456d8ada2ce2690c5e90cfd347e1368c728a0713dc28184a89a3b034c238815e9a37093c12081b29a3302845544d179a2e2e6454c4d1795ba2aa46278ad9166a2b4c1c28413071e2f9c540807915be0e7c5f8804315852cc60a3868a891700ec59840ed83ba122a029c07100da014c0764beb865a2fac24d4c77832e07f403181a896db09c4634431984ea31da18ac20f04e2095a11bc319046e0c524c0c51916da2f821aac0550072260403683f909760d5268ac03900aa01ba06cc37f01b122fe2d688be89170e0c2454cf3870a33ca64fc32b193d332e1bf8cca89d70e8c2754b4381522d0a5e9c04517a51576178855c879b0e341e64225835a0892689c6690e591a461bf86908ccb0e7c3324d11909e319c04c4c9b8972201a148c32b198105560aa82911935343e1c2845d899a2fb45dd41bd899a1172021c04303792ebe0f08bae965f048c59784a6996f0aec0e34bdb996e0632577c3050b3d0766007801500d9074e0ec81d295c7073c0eb8aee93fb073c4c8c49516e90f761ee8abe917f16942d588be8b8f09dc663448b8056171c03f43dd83ba075c5714353957e28140e889fc837b0f745c840ab865e04d4210848701560dec0de8bdb09160d4a098c3d9090e10840988454885310a44c84d0d82722cea685c4cd17730e145dc43cd874e0f32684c15308f1328e1c38ca29a0f04cc0454d05819630ec619460f8b66183a681c21b17aa069a06ac0d301aa025262ac097060602522aec55d0509201e02d83ad06a508561098215065e31523fdc219100d1fe6108820f0ff61fe2680c2a7104133fe0f18cfa99fb07945994cfb84960924109821103ea07024b5c907034625ba47fc8ff034625aa67cc36308813276196803f170d1abe01986ae97e709241268211042a04245f98c9c97a7084c1078bd2972f044c091811512aa2e5c4a346af8426085419786ae975304d45cb47fd884a2ea2334c04f0cd11fee3fe82a10ff532be2bf88a8972f108464e499181520a3c65743bd8712077c67240ab87d602aa112c2250946062a055c0ab0779171e4c885c6838b0a2c0e281c106e62e5a67bc153193533d60548cae99c30e146704cf38af632aa678c28b028919a61968039170d17ae2f586688e5b00e45cf47278e4e05c439649939326277401689fc932700a40138a6882af0ebc0ab49918c620cf24adc9911326095a4acc95912b6095a62cc0d302bd161e2c38c5899bf15142a484f509fe337a675cceb145d33be5f9810e99db0b5406247e180be1f821dec3cf07790d4602a835081d300d407480c7042a095a675c127145133a62bf8b9c88d70e8c20c814908d5339e1d3847a9757083c10981888fe7123c5d541618b4a05823e3c7f300be1f1a672c57d09bd30be1358c2e96eb0e0c2538b750d21338e24a86a897ef0e7c5fb4ce18af6137a66fc4a909910d961b285e9965a1102064c075083217a4064435580aa0d525fbc57b099a0e0c03a832908fe104c5e78bf70cf2337619b8caa893b14142c5448d893a12cc2464cab899a136245ac57d06bd0486266857d02422c7231bc5a90b4a22d2308c495195510c603a86350c5e18dc34086110b9a1384218807e987b049c61e4b67892a13821ebc3d716cd336e210813708b1336601a8b9e983704546678c1a949f0a2c5274b1f81e22c7a610c3c30826308266bc1230af62c72111c0410445327e1cc8c9e99ab013c5914cd38a5e12a2668c0f107b2103a667c39f193d30762668bad166e2ee206ccccb183a0362666cb8906bd332e20b83c3023210ea664c1d50b020d7a22bc571077e115a24bc66f092d331e17b831c998b15142064cc3899a2f3a660c4cd0736184265fc1d50b022ff265ec2fb0b45188e31182b4997700ec09c81e501050ace18682b289bf133426f4b8b807a078c5c5421f82ca078410f81909973170434d4cb785aa063a018c4cd006132d631a868106bd191e03c864699670be4167831a8c1f0aa40b04031806212540e8860e9963083c109818e845b060413882d5045903a601a80e9014e0302657c12f021d32b60698256995713343074ba783c22e9a5dcc1d517712ea61d7815317512ff62668bfc856707542be82b309bd188e311868297e30ca45f84ca9806212545e885f702f5) (ReplayFast.packedGroup 6 0xf424784c10972245448e88e9070233ec0e081c7123e201c0f584cb122e24841cd8357067618d4340868d19e613645938bbf123216942d3891b090623420bcc081039600dc0d78baa82c300f45d840e981462412040c7f5129a0584040896107120924125823f0a02083c4ae81790b9618d405188ef0cd233544a9894b00562fa403f83bf02262e5c074893a82f3133411f824906460e24108820f0d0206f41de8bbb0ae2254424782dd03c2252c6168953180605e2040c081121908264868179814623ba040c161071e0ea4124824d0102079460b8b1b001a0254570815e8103092c0b0894d041208fc5cc81b30a1613ec0408b1b166600ec2548179042a1fb44b3897b092a203a10ac23f09f6141c1248211041e163418e84da82f3083c482896d1566250c0d187fa8103092c0b0894d041208fc5cc81b3010205e4482896d1566068c1924179929a0584104824b047e06cc34b838f167605e4124824d099a08544b3893d1152322c4bf421589f6092c11f81b30a0e0924108820f064a163418e8215061a1fe210ac4e9121105e628584fb0952092c124823f049a083c4b5895b12de260c4a2898704321254412408182c2253411f8b99071e0ea41248081042a05e400c82ed013206e41bd831b088e0dcc4a8824b02c22534104823f0366106c4138834883705844a682090a0e09244b588ff06560e6c2cf841b0346018c4b689710afa22da20dc411120a24242be88cb0eee165c5fe8903070a106c4804373888e092c0b0894d041208fc0d9837289d3068c4b844478a0e13ec223859085db05844a68b9902f2092c2858081042a12dc104823f0366141c27d8249012632cc2cf858d05da0dce103882111662ada176c211041e0bb43f681fd10fe2214150850c85db08441078819105220c44118837106a1394150898282f302041258209047e06cc1d4850b09f6327404a8b87095232cc0bc82ed09d212544828ab306e62652274c98911f625ec1b9c30d03461c3a176c4fb0a0e16344b6896712e20c342be877884130e3c1d4850b0a0e13ec124823f0d1619a40278b79006601cc6598b8703c60794254817905da01ac2cf89710b1a0ed4203820885db141c27d824900d6167c2c683b5080e08244ca84951311082645987750ef216943bd41798a0e0924108820f0ec21dc43a88207052e1c6426387b30b3e2adc2d687b682c325340b089250496142c25b84b9095605e410486af0fde300c176809f12390bb61b981ef0746133427486870cf6027c4888bd11229082625c84ab02f20284483890503de0e8c26684e9013e1a1c474867b0fd21a2447a8bd111f505860b08925041207bc05089068413092c12481f519f6028410481e50c01082648289090a0e13ec124823f11f20c742c685a082c305e4125824903ea141c109821102c208242cf81c905da24e4038836d162e311c285850709f6101c26484a900720d041fc8a030aba07fc0fe88371066169441a455d8a1a157410385a9103d0bb61b682490a0e167c623824b03ea142c27d895d03de01c458b8407099212a401c834107f2280c286855d040e0bb440f455d911e22544458891111a16941a4898a85db0844107820705da205440b829704b6157430c8627062616b4203881a8413092411f832282c305e43f782090492141c27d823f0982167c18e858d02d2092c12481f502c207f40ff883719fe0dcc272883082c30844107850d0c1e225443f888511220a840b0460f840e2054307881a8a1b20741038892841305e401b8bab03ce249404f890c82f3130c2638179035e08244bb8907014224da104c4c3098e05e40d782090a1a18043f5c38f18a1180630088eb013e23a2300c0a30142242a286c601049609240fa850709f608fc18e858d0a19180648280a11269143628688eb121223e40f785a1861a15f4449450d814602845cc890a841324b447b809d1732244a0bcc24b047e06cc60181a1049207d40bc88ad129a0924283859f06e624940f7809f122a248448e8bd1092a1a0c45288a10c0216b41044373923e027c49b417992ba252c125823f036631146018179155225cc4ba84950b4105e6125823f0366300c12485070b3e06840fa817906e61fd44a98211041e0e042668c2d092a1a0c45288891142220c300826104120a5c2d6898086e7300c0f788a7126a24e449884950fd505e6125823f03660e3c12481f5042608440bc81c906e630520bccc030492141c2cf824b03ea13ec2c58179131e26344c28933092a07bc45288a10b4a228a0bcc4fb180602b428683e10a0e162c124859f049607d411f8211041e254c19183c3110208644538899110e227444d889f092a156c2d28178914f07bc61c892e910322040ff88a691532acc671897a8fdf00dc65847ed92ce068c47c43258422083c3f688a906491fb6108820f0fda0a6c68047ed8422083c3f682970fdd22a614a8249047e0c6a413c211041e208c15088289043084410788270422083c14e82a910411fe62be87f9115e0a7c45448b3861a2542456c9111256027c4b247f5847e092c124824d12b116862d087eb8a0e13ec124823f0422083c14a857d063a163446188ad052e22ca3f4c03d196116860f28a9a88e711cc18380db0b4214141f943b987722f02179c2f3019618320fcc7f50fd207e43f547f583fa080c3fa4d378662))) (q (q (ReplayFast.packedGroup 6 0x4aa2d0c0650ae9164e12f8c6c8b2302d405886c48b0b296c08a89ea8aeb148c0b88d028abb178c619454b8a322da2165c26f05960c72288c549033e095a286c2e9032e098c2fc450b8716308a280c1830b2513ee04f8aa489df027c54f44e980722e42233c47b08cd1036263840c89b7152c66244d1833a084220ec38d1829045608a8004879f2d4c20e83cf0b0d0d3e2a58549069d12b647088e30b662302248c0b5043911ee23d885b0b4a216223dc5ad0b5221e2233c87d10ba16cc43d43c199da0302185c1e5109508a610c81a30be905f61378277031d04f609e8a3302fa28941968a2b144e2cac31a868117a228d2100c36900260794043413d82fa04f44ec832f145a0cb4515835713420da400c836f0c5a30544c88a2e827b289c09e8a37061a28a41978a2d065a28ac1ab8c39134105f60be82010306289c0f189d900260064051806d1341080611489d909d204f418581af0e22289c100872a861705f41968a2b065e28b4199801f00260cc400c8929124a0d5c4d081af00de2c7c251818909a22f320bec13d02fa27640f1822986d2004c043417d865a28ac00f80131246249c23d85111466289c233817d1426063c11485330a7214b4514830d061612b438c87210e261c742488575078232e42a7447b86660cc4494892508f6143a233c01f0026289c0be818f044e119c51444ad840e289a23dc24b1452289c233c30d146d05f60d7847a827b0ccc1988929124a119c0be89d9027a12b4277822909a112b626d813d827a284c0be89d914660cb4515837506d20ccc512849503ba1dc45ba84a9145e14d42978b4e827b05f44ec8467052a28cc1968a2b066602b4256813d145e13ec512849503ba1dc439484a905aa0b6c29487490ef21dd42bd8261130113ee1968a2b065e28b400c8b1f13420d5c3b444ef803e004c27744ad82fa2764233801f002612b411384db09df063c0d784e988f6289a26dc46706660cc4494892509461346125850e895b28cc1968a2b0666004c00e8a25092a1dc425485350a6e031a0bec46714660cb45158333002600740be8a25092a1dc425485350a6e12b46528a12895b28cc1968a2b02fa289424a8771066612a429b87490a6a1dac23380b507861b9409f8a2e82fb119c1968a2b06d2007c009833116ae022c0f38a2f0272284c1e1876b07c2128c0be447b81462682233c36906de30542c78a29146e119c2be8a3288cf28dc5148a2706420c343bc4447882615ec5e44439827e306220dc53304610f8e2b08b948793066c27284ac877b02e462643b98be218721c9c19703f606921b9c3850af63334694436d877e320a1a6c1d115350c962ad8286863706740d942ed839e072c4f980891566073459e8a948113073c4f981cb182e00145998abf05da28cc1c783a916360224686800d027e298c04a8acf028e322406c42ed814231144dc41cf83ae073c54a80a3013e26e466a8a32849713441468bae84930a2c0e38167084d00160028a730492278405181cf1352092c5384249800a072c5398b3d14e2074453e423f98aa057a002c2ed135229cc11f800504910bb60028a7105da078c62242ed800a29c44f0824b94e6027c66a8a1c84932e64538423f81462782002ca7d14e6092c4f082491352068c0028a75047e29ec344848f186a0efc63f8a791502093620983850d6615ec23f84390cfd08fe3448393007e0cb44a48947074e31fc24d848517d629e42b0856709861304540857b107d001612589e1071e2b8453d823f049226a41ab8a7707020ca453981a309da29fc53c84cd17a232a41cf84130d0200143094249849627845398949128e00cc1c78b9f143a29fc0f784cd049229d45e8867915c2190c5408bbf14f5092612589e1049a0e14124424d84962784344848f186a0cb453f8a73128e25240198b9f143a07bc03b823914ee0cac1c78bbb0cf2173c3218cc1185613ac20881470b2a119c53d83a717de0ee423d423f847e29d41c08495165618d43408bbb14fd08fe1268a7705da26a453981a3049627841c9803f047e2e4424783bf16661a5c53f81130736028450e8c2308fa112c26184c114f22a0462f882d1072321c0ff85ad0d0e2c9a176ca7f0496278401f8949128e0bb45cf8a1c85db133412589e107262c3c247824d14ee0cac539807703de31fc53c8385177619e42e786390c8633045e78c2b069a13ac2088a7b028e0f8c2ca8ce6849b092c4f0824d047226a2126c24b13c21a245398c9b01422872125ca730496028c4d4424b94fe092c53a8a731292251c396809f1439092e1c4802914e625244a38bd10d06173403f809f143a336464585e0849331fc53c423f87160d0a040c2b1016a020210ac0b10b6618a411d8b5c8427145c1db866684230c0c65642098a3e0aa410d41c1819a03920c5c52d18c905e629682750465038e06680e281d30b245da40818a3a087430485bf0c9e1ac41e484ef0b09008e4a680e9004602040e582130422062c0e881d51222259c0e3836d0102072c28384fb049208fc108820f02f1062e07480230102072c28384fb049208fc108820f12da24741c781cd156605e6044813f0b160c8c16e40e9804602040eb81cf12d9008e0bc80810046075c074402382f202040e58213041e008c2618191007a0822011c1790102072c1098211041e06240c58bd30046) (ReplayFast.packedGroup 6 0x317c15c82d1021e02fc2c286ef0dda19ac2d2857b0de232f40358483141d091e3408cf504de09e413b82470c260ebc190802304020cb400f80130ca6314c39782d30e621694399868d95de140c26442d386660cb40098331003a0b4c2c386dd017e27f2340c3210d020ae469743af84f633d41bb801f075e0c8a0bbc1770641194e1968377003e004c1a98baf056e194c0c4468186ee007c0e1466b8dde1bb42d886e88cd311c4592466786ee007c0e34661865a1612327c32d0b0a0f76009801d017e100c063435387ba0d4a149c293141918b6316864f0f5e16943d6464f8b5616c43e1462d8f7e1f042d387aa8c570adc0e346298a620f8230cc6f708e61db2309c333065e2c2a307c0f915091826393816d02de1d42300c34907f61db22fcc4c105d10ac615887888beb17c43e185af0f5917c62da85a90f5d17862da85b70f7d103e20787bf0b6e1eb22edc3490f41172e1368c948aa70d243b6454f8f8216a43df454b8402103c2d985a9109e1f02268c2010ef21dd42d285b10ef6213c3b74481955611361868a9c857b0af416881c6881f16cc2da87aa87971b4c2d986c88783191434e8c0a875f0bd40e443938e4216a4391431b8a8e157c5d0420984b60822074c7510f261b443cf825f016603a218bc7870f1216943c6431383ee1cda188c2ff0e410bf617e87ba85ff1c3c2d9871c85fb1ee42d9877285d31da43c385b30f110afe3a785af0ead0ac603286d48403080415889f685330dd414c42b19552008c00980a3013e258c4de8b9f146d0ab605089bc845309dc68d420197320ac4156832f1552080455b822903aa2b72114caa915962b744de8a99057e0e040128357092a08a2158c2b118722ada158cc4503c60ac415fcd1714cd0ac615680731532086414a8013003201ac03683bd09861d4424a8adc855b0cb4561417786d2004c04382cf0109001e00381768557028c55442a986d20dbc1da42a38dca1d641518778854b09145bb4299803a042c1628110852704545b78a6e847703141e08c628037006c0874237870a30d434483bf091e3334220423584fa1342117c55f0a4e163210ac27716f9061652c818513b604944f7408981122a920fbc7430b661d020c3c5b30b5a210a0c2ca5913d105fe21283af1a11040e17c82f7013103a61db80e30bb60f2a072c51f02da086c5ea81f681a3097c057851f05621a4a040c0e90102034446e82db0be1034607288ab0102034446d88b902fe22c41628a9b036e040a0bfc5b317c21a6c30b82a4820707fc44b40e581020b5406880e911b622e4133810311ba144c2d9854f0d4a1a9c2de862b02fe20f413885f5030202e407287e282ff0b541038a9a8103034407488db117205fc46e8081115616cc28982670a9e16cc289880104ce1a7435386610c56061c3f18403119a10dc33588b1036e06120c3c5b304ce1a9c31586a50b7a08541898237119a0b9c1fa88b1119e0afc63980ad0bea081c41e408191b603a4068880102fe020446e4185912e07fc1884081917216cc1338185119a10dc04041858b66144c5f082670d3a181410e80af08061f8a0bfc80101a203a446d88b904ce040c455817f119a100c1fa87e3119e03342a5417f91b622e407480d1020622ac28c880104ce1244302869d0aa1040e3c6853305ae1132068c8b911b60a5406888dd0206200414d82a7116222ac2b285330b19040e46d88b901d2034446e82950be1034614a82670b660abc154829d100222ac45880d10fc6040c41e82710bea060405e822f119a13dc50482930d4a20142de818482070a54133817f11aa14dc0c38235017a233450486a70c56040a0c2c0cb169905fe63c86a70c56099c081c1b7112e0ba40fd831681a3083c3c6827301720ef45f285f502d206140bf88d5107a034463c80f70d4601742fd869f034e235c44b82fd0a2103a646d88b904ce040c45582990d4617ec074823b10ca0aac14a82ad11ba0abc14e8801116202e411683bd107a05a41c985ca855b09cc14a8267180218046348801107a05a414d85e0855708ec4328103115603a413988db1172234c2db82ab18020b5c4008c7b17ca233446a843309010aae11d886511b6040c45582990d3a198445c88d30b6e23742898ab7057e0b544588801086a31f211dc0e911b6040c45582990d4e18ac45c88d30b6e08ea152c2e7168d08ee17f82ad05562374600880081d303a441e88d311721f8c46d82990d4e18ac35285bd0b6e099c103831704762d2a074c8d311721f8c46d810311560a64353862b0d4a16f42db8271054a060443280e905ff081411b40e984ce0a5415680e911ba201429980cb169a08c2152c103115609c446988b90fc6236c14c86a70c561a942de85b704ce039414a822f0a72103a072c313162a0ba4072889700ba0c6a14cc8b911a616dc13385528207236c46988b90b6e2f8445c88d30d4e18ac46d81030b6e08dc46d826702061a9c31585b706260ba41738897116206dc1028864820716dc13382a5052e219445881b7112e2f84353862b0bf103a615688dd05320aac458880102060bfc074460185ae2db22fcc1ff05d20c5a2fac181188511362c6844d07621582188c2e9062117c6227858e8bc70a5419045e1872622c42e5c1b7112d07de0fb8c6e82532dec09485ed0c3908f62a1823d0caa0fa2095c129022a)) (q (ReplayFast.packedGroup 6 0x80419680130032140c29485f901be153c57781f703f601b40bac0631385037e10080d30a5206842d9806881a7091c1008333065a034c06f84a90a0614a429785370bf21dd43bc87490b4a130c1308c0b0ef61c3c3518aef0bf631dc39b40df848e1dc412380df0ef206ac005844f0551039e2d5877a81bf0cb455f80d3001606ac1238201065e146c2be857309ae1ca407387750a7a16942d8877b0ede112c3b581750e1e194c1358737032e037c5738979092605c43a483bd0d92154434d869d05e6084c30c417583560ddc00f80fb058a05be0e480dd02d70c142c140fb865a2aaa073c247065a2afc100857d01a606ac07384c70e1d039e06f832d15ce318c0b8874881bf0cb455f86e71519034e0d5801f01a6004c06f8bdb052a091c3b8832d157e039c3a4852301f6131c3ba40e785b20b543bc84d70e51037e12380d30ee205a4005842d0356080419680df0ef2146c55f857d09ae1ca407387750b621dbc225876b01f6060438784f116c503ee3b88169003e004c3a4818f18d612fc30387730cde0b4a073c0df01a6002c1ba8369003e004c07384530a560c642ef40e7865a0cbc100824701be1de455f857d15fa12f43b986010ed1037e069800b085a06ac123844f08a21dbc3b582470ee214840b4820101be1dd42d5877b09e2157c605858d0a661d2206fc7710a4205a400f8013098e12f40c787730316122405684990c9a039a069c00b0356091c10080d301be113c297858d0ede157c3bd85ab09821dd206fc2470ef20804199832d06620cbc55f857d0aee2bf44be84a30bf2130c26084b90e1e1dd43b985a50b6209ac0cc83490ef61dbc3b68b4908e60ff436e875881a705a40d58247052a034c16d82d503061de43a4870f0a3e097410d86050d3a17845b1877481a706ac123837701a6037c1608bae81bf1de41008377003e004c0c484c50eea16943bd86b10a01034e1bb82c9175d002e0d580d306ee091c00580df0ef1002e19682010d2610545838247001614a43b884c70e1e05c40b786e280170cb41008693082a0f0458382470d720c9c19787750b4a2afc3bd857b0db212fc26187730ed21dc41a483470696135c26984d50eda1ca423982d5058a0a6437b87490eb22a1c0ba816b01f603f400546d9848e08043ba85b10ede16943bd832d0ae22afc17f86e70ee217e425c86d90ee51b9e26b81710dc71ca416a87488db3091c1968331065e12ac1a484c90eda140c5b5469384020f041968b070ae2091c199801f00260cc419786930eea14f42d285130b622afc3bd876f0af61b645ed82ff0bf2128c25c826b16921dcc3ac819906921db423983fd0dbb1bdc68286c88db30da40d78c51141d1a4e1968201160e178600f80130982131c5ed444d85aa1a4a069c0d3087f08041968c08882b2bb42bd8aea87830cb41978b050af62c0a1afc34907f61e7a0f3c065139d034e1bb80d30356037e2c782db003e0b240e340d381be06ac1238201065a17843df8abf01a61b641e08721039605a4196801f0026113424082d5058a079c5ed87550eca34ac2478c6b05ce0d7c301867f0c2e2cb41038af5140a10fc6518414878305a43df8181030612fc3aa87b505fa146424483c109311b6610087bf0b5a1f0c1bb801f0db1034e10087bf0b5a1f0c1bb801f01a61b660e186b186ee007c577856b038d034e10087bf0b5a1f0c2f087ad00320dbc03480d3060a0674427868d812a07d2069c20103ee08041bb832d003e11340ff8af1058a0722034c2010f7e16b43e185e10f5a091c03486d501ba194c0fb813d0e0a0c1c069847102c5194e19686130d19037600c836f109e0252034c0dd0e421b541968013003201a402f89b0842f0cb424040df8356085c32980df0d620b5463146b181be131c35846b381660d2453646b18eaa14a43da87210d5f05c41968a8c8a530ccc196852881bf130400f801301be177e263818e81bf05a416a81810316312439080ad0daa098c25e82b10f76037c2ef869e8ca7007c00986530982131c0c6465383560ccc19686af0ca614a629484a88d5f0ddc00f8c630d270b040e34653842e1ed43988377003e1d542918b0902e6181c33781c30c261eec169c4890931085e0d58377003e163c293858b0aca0b6c0e341ab848e080437282d30ca61bb40d585b50b5e1bbc3788527181906ae0d586e10ca61bb43748407003a004c20080c103161514107852d1742092c0bc41ab8dd2194c37682d3048e1b9419680130662007410b825b0d261aec05f86af0dde163c293829507c2162c60686e70aca1bc42928b710dc606ac30146af842e194c37682d3048e1b941008333065a0cc42b885a9160e1bc416f8abf169215ec2958a6f01661b9a349c653080e1bb2329c2470dca080400c836f0b6616dc2d686ef0dd21bc46028b2101361b7c36c813d811e04f2169c2470dca08041ba8333065a0cc400c836f003a194c34986ed0b6e16b437486f10a8e3014590855f0046026c36f810b0db2161c5d08b110a661b8c370829705a51a4e12386e50ca6080419983310a8a121c37485af0de21a060118587045d194e100837506d21164377845b0b661004376448386ea14ac69b43af927e161a169c08f148d0af61bb801f05790b461b480130109091e0bb83af065a2afc10083750026006400e83210d0233d413c826f048e) (q (ReplayFast.packedGroup 6 0xf0454380f9097a1bdc3b4877308e6154a034c0d30016044c009801d00d207de63a80c680d3091c0ba80fb0e921de4069800b02260804199832d06620a7c58382df169214ac3b5843700d105d6069852702e903ee069800b02260dd41b4832d0526101422d82990016044c00980fb003a034c1498405018e0da41ba845b065a1d543cc80b514de10cc3d680e903ed0a4e149800b0226034c14f843e85330a6455f429f86ea0da422c829b8802116a14cc2010af60cb455d42938016044c07d8013003a02fc19686d50eaa079e0578a5a81f7034c005811304020dd41b48333065a004c1988019003a0cbc2968b49021e082422c84c7097a0a6c07d806f052603041fb82990daa1e8c3c4872103ce1eea14dc00b02260dd41b4845901a60804196832f080a0ffc14c87a30f321e243d687bb069210cc58142998b6a0f043ce878106921ea2117c1790116062a104c0d30016044c1b48013003a101c20080c102f2062c045866081f703ec00540d3848e080406982090eea1de42d2877b17ae002c08982470412080406987790eea16c43b785a50ef603a41968abf0af615cc2be822f052f134437b422f8eb203e4143861d0bda04aa10bc4030d910826005811306d2004c042800b02260804069840f01ce03a4327800b02260804069840f01ce03a433082130412089c110884f042e194c182819d03ea1a2c0d9421781ce19841098d2e8413002c089820101a6103c07380e9109e0cb410b85b30ec608243814217865a1d94104870484270ccc1988b1104562d22074c375003a043c334810a81cf153c2d985ad0f85034e005811306ea0cb400e80d301ce06ac08780e90b0a03ee08982d081d306ac005801d02260dd40878377003e060c089836916760cb407d8cef13d5039e00581130026007407480c707b2039a0bac5470abe008c5d040e78016044c009801d018e14c412382010b160f742af817501ce1dba074c00b048e0cb419880e90e92098428c82130b1e0a54605869d0c0a1244314876a84270804123800b00460cb4109877b0b561dbc224876b016a296a109c55f0a8e044c1ba836906660cb4198801d0b0e2e84298876b08aa02d45908a6b02160a7c588875881d30804199832d066216b4074853107c211240ba85470abe008c1eb40e981d2002c0898369065a004c06f858f0016044c1ba801d182107de196811306d2004c06f40e98016044c1ba8369065a11540748a5b02260dd4196801d02de2c840858b1103ee08243a380b50eb9082614d860e83ef1bd405a86fa81d30ccc19880e902de151c0d2416f8f3602d43ab40e986660cb41988941075d034e0058113048e0804199832d00260cc400e877501a603a4224879702de1d4c06382a7016a250449f81f682df002c1238775035605ba0fbc58714d506ae2998565058616320b7c32d0ec60a6c5558377003e060a074c2010016091c3ba80d302260ddc196801f0662163c074853114060f842b2818307b903a62c7800b06ee007c0b7856501d2060e16b81c681d3044c009801d018e03a20b7c7970b1e002c089832d003e004c00e858b16b614cc3d98753018e02d407482c703221cbc0b98a6881d30cb4089837506d2004c00e810f01bf021414940d382260dd41b4832d002600740ba87ab0a8e157c0118ba10a6214cc22a80c70f2e1d4c2198069816a29ba005c24704020ccc19683310356002c069806901be03a40b7844f02ea151c0118587090105be0b4832d003e004c2078abf089605bc188818f04c617e425c82fd0332060c2d987990eaa145c617830d0cd9060e3a987970f7e14742be80631a0505be26184bf05fa05bc33986450b7e1a740c1875304121efa0c1c5b318161d520b7c16f0b661e643da84890a2e12620b7c7b30f7e146c169416b890e103a06fc0df03561784034c06901d306ac06f8377003e113206fc201042e034a034c0d3001606ac123820106660cc406f848f01d207dc207844b0a7601a43df87530a9e2d2406e832d02d6060c17f416b86ee007c0b5406981d2037c24781f70356002c10080d3081e112c29d83770666007c19885b30b5a1f0c5a4816f00d105ae0b581c883ef034c07481ab0016113c1008175180a0ddc00f87f1060207220bac1750f5e16b43d541758b6e16bc3e040e981a6002c0d5820101d2113c0ba81f7045e131c38b85af0e4507de2a2800b06660cc40d2c0230b0d05d607485270356002c22780df091e034c100832d02ea141c4b4858d05b618220bac5270a8a0ccc19683310b0e2e841178565057e05c457382970ebe16bc3b340e981be034c10080e90eaa096c29184c70e4205c425e87bb0332122424c86730b7e17fc10d830d034903a607480df02ea1abc3a54175865a06840698013003201b41038174830705c454640e981be146c06982010b6a002c21681ab065a2afc2b984c70e1a1c5c105844b07f61c4c38a8543076e0f1432486510b8216fc249820881bf034c00581ab048e08041968013003a0cbc07480df030614a43da87510e3216d43d384bf08960fec3d884070f261e0c3cf86d1018a1aca0c1c31109861ed42d987b281d30ccc196844f01d2334c3d385b70f6503a619983310a8a14a43d385af0d021eda06fc0d3001606ac10080df0f6a1d442d985b50a3e1ecc3d3844b07f61e0c031840701d1037e06981a1048e) (ReplayFast.packedGroup 6 0x1a43e184b905fa103c3df826709860c440a582e9060a2bbc2d1884f0ad6117c23687050eca1e8c175820d0692033c11e409b84020c2405d80690f86103c261831105d200641b7831303f6213c382809b002600640368063011e268a0a5c199032e0bf4309831281c30d243d140bb898201a43e184bd0f761ed400583330662131c3908789066e1e642958b490eca06642a082e7041a101436a826500ca0fdc3d180cd0bb20702058c52b029501a61008333065e16d403480b10176038437485f5161a2bbc26087a909ee15ac3d384c70ebe1c5c14e826303321e040ba84050d9e01942ba874f029709d405e82310bc208ca070c0bb00d202c400584010982184c09483fb060a2bbc42785a30aae15ac22f8407098e038406f82eb02d61c4c3ca86cd0f1e052c3ae416b866e1c643d886d10f3e1d840a5c263033203341a4820d04790386388877d0f061b2c3bf875b0f0a098c0cc851d019a150c1db820d05ce064a05dc0690162002c05d80e10802213c26081298f1a1edc19b879a81c308042da832f0bea1cf4239879d098e1c5c131819703f612f426087a90f4e1e040ba8349080a12bc36786770bfe31c205dc069016208042da80bb0e7a1bfc263871703f608042fa8333066212f43d487810a8205d4202852b0d9e2d2406580650ebe083428640bb80d202c400c801301a6038403684070175038600c836f01360c2400584c50802037c09e873f066e1cea06fc701066e1bea069c01906de026c1848739027a1be205dc01906de026c05d86c30e16018410389ac81770c2409e81ff0d7a1bcc1fd80610dfa23c447680cd0a1902c610085b3061200641b786ed01ce152c38180b10ec615ac57780d28163152c10083090b660ddc00f82830ab60a7405883cb0176098c12d83110ea602e411681c681770804207820d0612039c05d870305d600641b780df060a319c23687a1019e0a1430d85bb032a1a3206fc703061200641b780d38626026c09e40b1853a156c1068309040216cc20780e70176152c38182eb04ca032c05885bb01a306541008333065e12dc17e819b06260c14633845f03ea02340a583b9050902ee1008333065e15042a182fd0f4212dc236824f0b4502c610085b30a961c0c14e82eb0c362d1a045c0dd02b901a610085b50b66004c00e8113055e01a405680d1081e039c074808b017e1b4c10982650ec602c42a587028163032c192861b0bba0382045c113040216d4068840f01ce03a418480ad055e16cc045870301a60bac05d83f90ea602c43d0820b04b631b43b18543019e180c302856b164a18342f7862715de117c0a5830f03da0c4a069c0ad055e044c009801d018e1e5c10984370ec60b9c07c812881a30344202840702ea1e02068c0ad022608041998013066200745e380c108020fdc2fa86cf081a1e745a484bd04ca1c5c2a180cd0ebe1ea40cc80e1041a0b9c2ec40b1815a0abc0898013003a1d4c05f825b18da180c30b83250e06022e1838d1c810b0c1c589406980d20214100840f0b66037c0b583f50ea6100c3d086d3019a0342042c1130402103c07380e906ea0da422d82d115c501a604580d30162044c14f8069055e080425e84c7098202142bd8579086e1d343ca87130f26096c636848902e2125c303408586d2004c04289de82eb002c3c884c1066e1e9a069c08b022601a419780d31a5a10dc08e879b097a03a41fd87950efa294c1a4878e81a7044c14f8a5e8163044c14f854506ee0da41b7820f0161022e089837706d20dbc069820f0116151414f80b18a5a062c1178ba115ca2b8a045c113040216cc184800b081e039c074811501be05ac3cb83c301620f2c04585370f6605be19b82e8811709cc073811306120da4199833116922f3411982e1011606041888207140d05ae196833101f714e41f040df82d60802069c113040216d406f806901a6101c3a780b50f21037e2d98309081e1d4c05780b50796100c3cb40d38b221d3405786cc80d31004241400b84020cb4123800b0226034c03480fb02ea037c14f811b157e060c3e1857b14de10040b741838402037c0c1832d001605d407d85a90eaa06940f386d4834b034c100806901be091c203811a8307002c08980d301be05d414f80fb048e080419687790e922afc2bd8a6f015e02d436484050ed5046e2fa877b0ef2169c3b740df81be034c2a2833306620694069852702ea002c089837506d20cb4009801d0b1a1594087808502360454505811713c5046e5358a510236277206fc0d30a4e05d4005811306ee0da4196801306de163c2c58ae501bd05d607d80d30016044c009801d03ed03ee1bb801f01f606ac0ba81830b1d05d607d80d30a5a083c2a2800b02260dd41b4833300260cc400e858703160c64060840708a903ee06980690016044c100837506d203ec10485f1053605d2104c20100d203ec06984c7072612f4196801300320cbc3e187890f7616bc3d6840707f601bc15889cf0f4505d6196820100d203ec55f837706ea034c2a2820f0a5a2e842b7800b055e17c457f828f041103ee0698545041e14b45d080690016044c123820106ee0dd41b4832d06de1dec3bc85a70ede08242008abf15ca116c2be8afe80d3034c0058113048e08041ba836906660cb4198801d065e05d407d877900d214b45a4810f0eb208243b78459086a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0be826f02ee02ec38e87190e1a1c4435f85cb00c21a744d5860502e6164c38480af059e1b6a05dc3210026007406589ab0176182416780e9017e1b842438ae28197017c03186ca8177007c0098019003a26ac3048171059e1b4405f86eb015e2692058c08b00fa002c13d82a9080213045be8128811701f4034800b06660cc43bd808b0e9202c426084bd01961dc43b986c904be02ec19b876b0a562d2426387590e1e0a840cc85a0817701a43b440b588021dac05d800a816301a403e877b06620cbc05880b50eda0fcc12885a2816b01a426880b500d21dd4100808b0e92147c13085b10ede0ba400586f708061dac19b877109720bf41a483e70c16154205ac20100d2022c3a4851f05d21b2406880b50ded03e60a4800481a301a426840b180d208043ba85b10ede022c3a4851f00fa1dec23684710eda1bdc05886c905d202d6034877504c202d43ac80d10caa1a9460540d180d21dd4067853d00fa1dec0b58d04816b01a403e8bd70ef502c6034807d0ef608043ba85b10ede11b43b684710dee033c22f808b0e92098420183e50ed5022e03e80690ef60804199833101621dd428985b10ede034407c8b49011611c405a408b80d201f43bd80b10eea144c10085b10ede034407480fb01161bda07dc331066601f4034877b01f22d2405887750a2608042d8876f01a2051c05a40f980d202c4100800b0a7214dc3b5816f0ee1034610082e900d203e4068876a81f30cb419880bd089603ea068c06900fa1dec00583770666007c19883370ee214dc5a4875901a21b245c082d5038d034610084c30622052c034877504d614f46828296816301a4068800b098202c404dc09b0ee10346034876900d21b94005837506d2004c00c84c10196131c3b886c90e1e01bc19b80650ed610043b78459086a26d2065c4c10ee2002c202809b81361daa05ac01d06ea044403486f70eb2156c10085b10ede1b94151828701f2186c30e85ed025610dc3b5821705de083403e80690ef6032c0688846816703e404789d7022a2842043c377003e15ac15c8aef038501f603482010b2a02cc316807d0b4a1dd404382010b4a02d417a8753003e004c00e832106460ae415d827704f21cbc376871d03121b4c05f816d015e295205ac2010b4a1d4c2ac853f06ee0dd400f801d0ec60bc41908667059e1bb408780b50e3a09dc67a81c8816b0a94150825d02361d040cb80b506460be438180f9000902d6105824104f21b4c0578c6d0c060bcc05a860c82370974150820b05ee184c67a87b904f2066436980af18da180c30b860d050e02d6066870308de1e82043c0b300d2080403e85a50eea0ddc00f826f19ea0724137808680fb01f43cc80690ef202d4137820101661654011800b062e0cdc3da80e78a6e038619180c186ee0dd412982f51a6901f61008595016618b405a84030a7201a43bc826f00460ddc1ba807d0f7615245d0856f010f0bd415b831c80fb08042ca80b3062e01a43bc80b5059a1bbc3df862d0026006419786d504da0304390806f056201f43a184e513aa0fd4070407d80d21de405a836900260bdc1658731010e080c03e899a818301a43bc80b501661efc1bb801f09861ed464a869b0cea0f243a182f70b8e0b2c31540b581661efc03487790eaa098405a8277097e1eec26187b5192a1a6c33a83c919ea1d0a05ac72101661d541008595016a1c843da87bf04c20c5c2648c950c261a8c3a185fb18ed02d605a879901661efc3aa851904c2082c10085950c5a12e43dd8317033214fc20183f50aa21b543d1869b019a0d2433a860d0b3212c205ac0b30eaa08042ca80c10f76039c05a872081cf080405985950016130c3da8337062d030605987bf0eaa146425f86130e421d0c0cb81fd16c21e2205ac31700c602cc3df851916c61a7430286a30bf6098403487790d3e05b439880b50bc6087205ac0690ef202d462f86ee8167130405987b50b2a002c1ba801300320dbc1978789066e1e640c184bd098e10141fb87ad0f761c8403782b10f4611d4231834913a502ce260802301ce165410085a702361e9c20080c1080e13043a8878308021e4c0098019003a0cbc36880c5016612f426387b100de1c64032835f134d046e10085a70b2a14fc1ba801300320dbc197811b02ea060c3c8840507ee1b3c263879d08ea12f438b806f019a1ea403282690692066460388fd13a619dc2cd86148307008c07385950802030420384010e9a060c0b8818a830710041fd878f0982060c0c5c4c70e25060e366801f0026006419781a100ca063c03789bf069212f43ca41758f0210043be411b8402169c01180e704f6165400583bf066e1e0425e84c70f0a1c44060874b02360fec3bf411b82e2097400583370a3615641db811b0b7e178c10d40c18a8a0ddc1ba8013003a101c2968ba10ade0bd415b831f0182062a08dc4890a7e19dc27983c90416083439c874b0eb60adc66340e78b2a01a40058201023610043b580bb89821dc404dc3370ed101a60058201061201a42ca85a90236039c20084c10f121e6419b87b480d301a43e182010176103c18487bf04ce026c3da82e90f7e002c19b8799192a1a6c3538b45109e1c145eb876502ea0fd43d141758a7a033c61d816b84020ccc1978195096e0bf40cd834906260fa422f8c668137026c10083090176) (ReplayFast.packedGroup 6 0xff457441fb986e07de1bc8c1283eb16041bf849517d207b431a8363194d07b61bf8c1f17d1079e2bd806e839b15f42bf8af8817702ec5f441c9892a22d20e1c381078e1a420e0c1230af6129c05785c906c617a20ddc6290a6212720cbc22b032d06ae1aa8b0e8027133400941a9996a2fa20d3c44b0d2d069614885c3094d000666485f700010686691859d0ad2037a0cdc6590d6d035e1bf80d680fb01ec03e40cd86f20332072c52501c902ae1d280aa833321cc42a85a910e1065e1ef80c2832712b445f88df0b5222f20c1c1250305063e11f809483130dfc0c4418b806a05ea0c4c6910cb6035a0c1c3c3005e02c2063cc13049210a421283df018d05f628284f707c1031e27c822b085602a409780c682f702a40104177843e2edc62041738152088a05bc3df084d00b633d86590b022ee40928cf8800f00b409281cd0432001c0e68219016d05b62c08ab682d704cc34b41638b2a0d9a0adc1cd043215fc15a413d80f22fd208bc117000904a6085842a8017002c1f1411d80162e1a085c00b0ac1038e0058bee81bf002c1bd40218016008206ec11d000900260048361191a05ea06bc3c30875034e0ea8581046d03362b681c68097119402540cb882e0012060c53904e208ca05ac351188e300c27484bb07f2345204dc00b015200ec0858b4302c606ec06b407d96fe0012034c1db0699007612e857480330e0426f401397d22cdc00f400b80fa01a410082a900260064242800b0b5a00743c38797080601ac3698061136e165c4dd401d80d20aa400980190802101c263871300d6032a005c07d00460aa400e800b0802149c0b6400b80fa008c00e816b00d2099c05a82a9090e1214005801d065a0cc45b281290f6e14c41f083f508061454056855d013502d6154848700fa01a40118201003a0cb419880190a5e05cc26084c30636163c0b48b2309720a5405a85ad0cda1e6c3ab822707c102d603e806905520cbc3c3871d0f721e5c103806307ea176c4e2407d80d2002c10082a9003a0da400c8485090e01f429781730982130c2c78b2318a202d42d687870e3a283c1038063139627244e68bf7133502d6011801d0a5e0c6c26080b480fb0aa41df80690016056c00e807d02522c8460280dd01a60cdc06f813d0e7d01f600582a900d2080400980190b5a030420384c700d601f4065c207019626b2060c787066e1eca05ac78d003a14bc25c84c300460c6c03487c10e461ef428b820703322d8204dc20100d216b43d28d1f0dad01a6005815b003a01a4298852f013501a60ad82a9016a1dd4005801d065a0cc43b480c10e1e130c3b883370ed611241f083f5080602b43b686c9019a01a42e5806116bd03060ad876902ee1dcc15480b50eea00741968331034209ac03184c902e605a434f85fd0bfe16f435380c10ed611241f083f5080602b43b680e30d9105de0ad82a9016a1dd430984bf09721cdc387877103fa065c28a8b6082eb1254544417386660cb4254417185b6163a0b7c1d505d9056e0ad832082db0c6c3cd416b8f2e1f04298831a82b70af400e407d8016130438c83370e21007603e801d06d22b8465e414b9566074c50084e2825702844dd41218142046e04f899880d309b41328774803b01a400e877880fb007403e87c281f727bc2c089e881d30de45c1408b824a022a073c385088d039612f8b7081c30e146944065804e0192068c02b1a49033e1ca84388183145c5b140bf87162b8200ec571003902ee1c284308167009c60d40b186fe0ce2057c02719ad022e1c28c20810f0e1460e408587022fc2037c387165d01960ef8120803f0e04616401d81160c8400e8377003e32dc10080b100ca022c00e862d16fa09bc190808705c5007604582010162019431682fb06ea0da4009801d18be0b2c5be83210cd611640bb8279057202fc0878ae280cb02c4045807d0016008c0328277042a12fc67a83230f821ef43a282f905ea030429e851303361c1c3b384c3025214e43ab82611a0a0342032c0b10116019403784b901661c7438d85130a7a0bec196833116fa0a9419080cf04b209e413782950e161afc386819b0416154434d869d05e61814379859316e211c404280ad015e1c4c0af84f70db604dc1f040b381661e1c28984b90f0a066413585510d4617ec5be80cf04f21ce406581fd035102ce059827916f902ce05986d304d20ddc00f8b7d0642033c13782950e821d4c072872f05720722059c51304d603840cb8b7d064202ec14a826f0026007436280e50d820ae416786c701d202fc35d817701ba056c05986bc81c309ac2898b7d064209bc14a80cf0e6a1b0c2a88b550d3a1c9430282cf0b2602bc36f40cf96fa090c06e8c9280df0194058808b00fa1f04391851304d601bc3ab80cf0e8a33d41908279052a1b5c2a88b550d3a1ccc30282cf0b2602bc37840cf80fa080405883170e461f04289808b032e038413c832304d614f417c82f50e0e1d9c1fe87a516c6033c61d86a681c31c8c0cb86d7017707f42b1406f8046022c13780e680cb008c058808b00fa002c100806f0f8204a43db83170e4602ec67a874500ca1d5c29c80e080cb05c403280d188061b5a032c5cb00ca2d6205dc7b70f821c8c13c826f0dae1d5c2e5806502e21a8c26485fb0c26069c3a2406f811602c41908295002600645be827900de)) (q (ReplayFast.packedGroup 6 0x1408b8646809b02ec00c811102c2026c0c6819103de27b44fb804d0b2e070405080910d0e046c0a3867b07220434128818b0702088a0c8c01913cd063600c89e701f202ec00c81ef13da27dc026859701210586276811082ab02ec1c08329074201dc5a08bdf08c230920a7c01913b6295c0b0814f02a905860168a5e82ab2e6452a414f94ca02844d2814f18fe0e8405d807717c6296c00284190109053e00c89da826300b44da412b805a2b4205dc02d159e13b455280bb15922b6c11381ef137201cc6278be3166a044c56a80050bce298a094c48702ca06b42618191031a106c22940ab815604861d2834e822300b400c89ee81d303a40478474814b30e4559408f8846159c06f402d805a023c095402d811e00b41c78130811f048408880a5005a104c047848f0d1204a40a78a89092a2a720a7c3a300ee086c042821e82530294094408f814a04a408880a504c215ec1d18385195619e43208643011d04f64dc8243135d04c65708aa2825700b41c780a515c202844db4121973200b2088caa7025602960888adb024200b45cc8111152a010c5318c03005a313c56a841300e6044c622842d18be2b7423f80a5000a083c5598bc50b1e2bcc10c8cae824304841bf802d022201cc0898c4f18722acc5528ad515ba165c23f8ce903363172090cabf022300b411c8111091e1a24090832906562ae2090c02d0222123c3448c4f00ee04841d18131157a12545cc8a928263123c3448c4f188a072c2668385179e19e46708657082601cc089838f1586125454c8c511552090c1094121805a04442478689158212545cc8a96822300b46278239005a01cc0898c4503960484088832b158e0dcc565412180e6044c62281cb15ae0dcc56f4111805a31140e58077074604442098d0e822313341d18385005a01cc0898c4503960e3c03b8ad90af633cc5518bfd0cfe105c30f8005041e2f9c5588a610566056c14181611525026e00c89f480a707843208130805b00b4090801913e624344fa890f13d60e2c01c8c0309d2126c24783bf13ee33cc33f8b2d01ce038c4f8402d803208b44f8812100322f644f6848513ea0e8c4f984cd06fe0ca44f381ef005a001409e85d10d0e30ac275809b15c100b60908019090a0e9c4868425029e00b402989da805b048400c89f513ce07bc4f989f70af62f644f68485074e13341e181c30026123c4f28037035e04440a38c2b0ba200b45c689e88223109423c8bd703b20442029c48502aa03c426d803500a508b620983a106fe0ca400c807713e627d4266863d0d0e279c0f781c113ed04860908019049e266a113c01913e5078632b867919e60db4073408f8262023c0e041db803227c20e0c4cd177d058e5c48ce0813f0ca45f6809e82130f0c009409f83b62d9a04dc14702c502461d1809b0121006600c823080a3014406e402997ba04c200cc09f09f604241d180190382089c5518485045a2a2462581df03c2131c01483bf186108b659c8018844f00641168b39044d08b60e081090032077c0f0823f155107de0e78aa68033027c00c8a56838300640e041df9896121c2638cd08383027c0d5ca5700862a72063c1f7018d04c62098c8e819313b44d9409d871a04c200cc01901920e2c04e81ab0459032608484fb013a027c06483a3011a153411789ad03822aa2064c4ed00330274116809f09de0cac1ce8aa703be08bc1c18aa5099a2aa40328a9b03822a841c68487083a0f3458b8aa30192001409b8cdb06e215c41df8265003219f43188be904c507062668383078600a42bd81c11512070c0e581af0fe62c8a0efcaa7180613a41c880bf091e0f4429a8aa115462a9420983870656253c0118077099a0a4406486790b8600140ef84a70c962a6c132c1dd04c730dc54441df870e13340ef8b288427084c5584249808a09241e88b9084c334644de420f826601ca0a5c20f0295065e194837f0d290146078812f032e01420a7c14f07dd07b62bd81ec84bf075c0e0401b826e0a2c00d425d89f212720b3c4f90a1104a605d89b88213027c55340ef8252037a028c0a9025e03bc5f9828b021211dc27f8167174a0c0c028425b871e2f9a12ccb170351094611789ea8317027c4f4405180a2062a084c0a9025e0a2c5f9842704aa094c08441a9874e06a2127c0a1013a279a124c49f1601038e1d380e2848f0e1468585811a41056e186815a80070d6c00140ab975202aa063ca4f018d090e1c28cbe805b0e14016415b824a056a055c39501550906085858a831b06345c28190817702845524029865200a426681dd092a02ea11fc02903ba2fdc308400983a20932001c003001108f6221835d087908c604e822c845f027c54e422d813e26b2115c0df07a6192a113c09f151108960ef8c60844705bc672421f814226aa10eca9d043702844d841a7834e30d210bc45916ca234a10ac9af16ae26aa0e6ca9b039a2aa20fac1db078604940fa421381c22ada107c9fb13f108360b781d11515080626c8457067907260ed81c883c3027c55041ab83563202000c1d1000106a621280de8137174c593406980d212540d44083807604b45f3808306d6026a063c0c7051630a20bdc04102f503fe0b2824b03c2080414440a5814a052407f85eb08d5082e1fa8ae882db15ec0b64209875a016c1f883ed031d0806112850e83fb) (q (ReplayFast.packedGroup 6 0xd0c4d583bf0a6a123c00489b5088a08aa04fc413070a0a440f040879376165c4d983990656104c25589b9070a133427386870c86196433d863d03c2039c679878b066e26c202ac3a900aa047203bc4cd0af60e1c03a8ce1163a19e4217829080ab0e9c23f83a901f100fe0cc885b0b5e21f201ec38107122812003c3050131000e0028a9d0bca295a000c001000612940504003800600040b58069000200fc0888049025600f41c781a31a1619f42eb85f3000e010c0ba4001800600f4024812b023601540ba8069010e028403b80130346125408883bf068a0002043c05502ea000c09686a080ab046c024812b000600f41c783c3013e0284683806902220494043824706ae104420980e901f20e9424283ed00a9027e08d803d0786004c034400380d200f45cc8003013e03340e881110b02001420b811f046e046a066c155029204e408f841701a5027e5cc8329007a0e141c784cd0142007c33c8005199e2b8407c4003973200f41c78049013e04ac08d80910142026c002803f0d12126c0e881a300f2105c24780e30006343c1cf80f8813f2e6403bc03d099a02840e8849519761aa40ba403d80ee00f45cc809e807b01a4086813b027e04d403b838f01fa0ca41c08111014200140ea803d00f2313c07c839f0832117424781e302ca03340948b8a821b0e3c5d180a100ef01dc01780fd98fe046a03bc02f090e0e3c1da804902560e941d3848700d20e0419484cd002600c400f83bf06ae19e45fd810d199e0572024cc39022e1a242478c35077e01cc0898c4503960e3c02e84cd009201dc54d83850b02138433f8b2d088208f420b841308fa058412c80fc8093045c02e813107220122098c117187230d41df8073022604441238413189e03e208bc117189e01cc0898c45039607240b1811c822f07640a7807300ba012409d8117092a2e64098414f80ba012420e839700e604d409d8c4f188a072c11c81d9029e045c0c6818b06560e0420c807908b9076602e804900e604fc088807300ba01dc0898b9903b2086405041d9823604741c081d883df0e7c20983850af6165c23486630cb219ec66e80e683b714c412041d983aa15f4186862319c9030e09780c2839303e4070811c83870e141484019803233aa0d6c01913b1066e00c8a4483230064519418d8032286a0c5c019142105d600c8a1282c30064510415d8032288a0aac019143d053e00c8a188293006451d4139803228e2098c019142904ae00c89a0823b006451b411b803228aa08bc019142d045600c8a3482230064514410d8032292207ec019148503e600c8a3081d3006451640c98032292a05dc019148102ae00c8a3e81430064512409f803228f204ec0191499026e00c892881230064492408d80560e0c0e7807e8107231445c8337117501de0248c8b00d30064513404980922a82026c24b049101264da8acf005b00645178049099a2e6c66a802d03d627fc4f7895512ae2aec5488cd9003e125452f86790ce2190c08a8ad3184e07045664049806600bc02783a9023a255c5c9402f803228ba016c9571a2500660268049003200b4017404d822201261e6804d189e006456b8069072a012400c80bb0746133463f848700ee2ac409f8b5700e627044e881d1023501de63f8019157a012405d81d500d200644db8be3000a0e0419481ef099a0e8c03b8b3509da2b1c530811715b2088c159857d0cf22ff42e780fd185501a6050804980920064551405581d2037a024c3cd0091013600c81da805f313c566401980320284026802f166a01260168aa0803300640178b35003200bc021838f0076012422f80bb005a023457d8af5138e2c6c02a80831a1a13341c081cb15ee2a0c54d8c9f0cf233945544019809200b400c8a07003201a44cc4049805e010c01783a10176006403b804902220274048899d133e265c1948381099a07bc0a484190c7a174461580c881230444034c1df005d012601783a1017600b403b804901220e04034813100e604e459c812b000a2abc54884cd08322ecc04f4091805e024409d8073136102460168aba80d32cd4017404984b600be0a78161005e02ec1c08329021a01341d08069099a121c04d804901f200140488647199e2a6c08986790c5e2d5c0ba8200809301a404d8aa90b2e043424380bb099a053c0b0802f009a0e3c22f813517c610840558bfb135a012454f83bf06ae055410b409b817601a4266816107020ca4086804d074201dc0f7809b177e0284343867b0c7a2f441118419000a2f8c10a409b817601a4266816107020ca4086804d029e0e8404d8ab702ba03e4048415d821a01345f182ac813704fc039826080d3026c0b0810d009a0e3c0a7845f01760234553895f15be257454b81d1090e01a409f830b079e30e460b81e50022133c4dd815d01f22f2c0d1880280d302ec55381d1156a0c340e482190afa19fc034861f077e0ad45fd811682c30434026816118fe062c039821b009a043463f8a9c831701340868c7f022604d454e804d029e07bc10e8239000a179c55c41619582043463f804c823702ec24a8381065201dc5ff83bf09ba2cdc5f4410d809a117c05d802d02562a8456984cd03de165c5df80a10d1e04344da85d5158a31140398c2b18be03e4099858f155e2ecc18688cb18ce224a086c2391369026e5cc804c8123) (ReplayFast.packedGroup 6 0x2028c05b0001010e3e680630fb500e600080390012010c029838b0752129425084c30972201c02889e513ce27b44f989f513ee068c6458ae1048227bc4f8857b0e3e027a028c0010716308c1d480530982129401c84c300122ccc61a81a70d2e317c5708403015e01445508acd15222b4402b8ad280a3000425283a90716014c2478c2308fa30d41df869702262b8405784031666317c2608039098600240288aa5152a2b6c56a8add00af068c2cb808100c21f42028c1cb00a22b7c1268ad680a3133402881e502d9010e02184c300a5011605288dc808700041c580a300de2ba454f8c8b15422b845518413070e0cd40d581230a1611f4021807b00ea01145c883bf080610ec02b86570cbe05140a08c850b9a132c253826515490116000838b0146322c55083350356048c5548ae11546014c247804515120194552406f80020e2c64580a315522b84285805d00a60ea41fa83fd068200340228b19012a12e406d880707e614145ad806e8193072c64b801a81870a0410840bf800201640ce8b1881770954129815e8167064c05985b10b5616dc46540b3816616bc2da88e68167231c2d388c881130b8464882e280a7000419f83d507160d0c00686890752142c04a8ae1010a051c029800107520e2c285833f010a100c1a1800d16320f541ed8b011806090400482ab00df01d41c58ae1016601bc0e981cf03ee02245508a9f013e2a8a037c00900de043455080b58af62a92059c0010716142c23e8335039606e40738411021a06ac55081e71549014e4fb89ed13de27c44f989f50732014a01cc0010072013c1c584e91846100c03540ab957e0d5c56440a591b216b445b40a180020824574409b83fa0002048c245177902363428000810b082c000407797860002039c6b50b7101be43180610fad01a611080c280af1f1c03080630f8901560a281850ffe01843e44051870a08f45c484d8809320d403188b6807b00042428086805f041c699402d8afe15ec559402b8002015c0a6809480530e7c1bf80291739009e000802b004e1894002802f017e0eac5708c4f06fa2b8c01e8acf141e00b4568403d882e00f455f899314b62ae44f58ac115860d4c604807700dd00f601e8a99152a295407189e4807b105c03c803d14ba298c532839b010900f620b83c3007a03b400989f4807b00044f982ed0146107c5988008805700040138625000a02fc0178a8914ae2a8454e83c30232105c55281ed1551009e0138c4f0281009e0158026805f00f4024802f000101260138140807b00040288009017e0eac31286a1000a2b8c02480a3154a295c54f8a0f153a00f41e1841716a20372028c001090a008c027868b17362b8401b8b8f16e5012600086250d422b8c00280bf075627ac4f689db13de105c4f9800113de0dfc1e18cd513ee00242bd80dc805f034c3f581428057034c000402780021ff467886248037074c0a540199916000600d811d000215ec0c84001800204ac00d811f035a10b400c819100d2047c0d680270056075c58e84cd022900660288018804f0004021811a803700bc00d800103be049200dc1170003006c0c88001035a0e1c09581750092046c1e18027023901261c384e9023a0efc013c25f00d1000662780008037006c0174001803600bc07c802702ea046c095841300aa06b41c78073009a044c06b81890cba1884046800103362e6405280ab02b60122046c0c9092a2e6405d40558786048c0c880fd0229009e07c8027025602d407440278046009a026c47d00aa0ed2013c131011a05a400d802f02ea04540c88027187a0132046c075003602840178175022a0644209838703ba0692032c1dd06e5006e00d839118fe04a200dc11b00d204b41e68131032205d41c1832901f2045426680b3000a121c210811501f2024404d802b071a0234343811d00ca070408881eb026e0f3c267801a8263047c0d6412d80d204b40d6819102de07440888b57014104b60e780688257047c094c1ad024b00240518068809b0444050809b0099047e08a80010321045e59a81ac821b028c00440fd88260e7c266838900ea0ca4015819719860d942e6862f00fe135c19e40e78752037a071c3c304bd03760128c1f0d55033e293858a815f16740d0838b0a0502761ab80308093012404e408d83ae171433d8c61037a044c5fc40878ffa2f5c0bf4009937602bc4dc84cd136e04ac1d48c8b136a104c0468999071e308c23e89bd0342165c2bd8665001a016c58d882b1366021c0b8800911c902be4dd80af133202341e689b4815f0e3c4dd8b99135a26ac05780cf1a1a33f44da89a5136204244dc40af825626b4069800500f226ec4d789b9079a26d420b8d0b070a19e414880ae81a70e3c1d481530ffa06a40df8098815f0eac4d9408d937226f4057808d1359001e2cf8159000d02be4db89ad039e104c1cf8389099a01d42bd80af17fa26941948043136102361c484cd0256073c05789a5011a1a6467b8c3f02260a0c15989ae811b073c26686ad0d06173433f8b2d0af604ac06e8005011a328c4d8847d0a1503361d48d1080130cac4dd8597073e0ec41d9812b08be0684011847d137226b42668665001a005c02c8057001226c424389b5019a0d240f740cd937223cc09580310f1626ac62b813c801326b44dc88f307620ecc01184a51722)))) (q (q (ReplayFast.packedGroup 6 0x14403680270161007600c803f00a201b40138019003a017c3fb803f00a201b40c2885d00a600dc02d802300e6015400c805100da01d41038813007227f443284c310ee0cdc0dd886a80e7006405d809b15c5017e01f805100be01b604280350011017e00c803f00a2014c01b805b028a0504015805500be018e27a84fd0b15017e01f8051006e015c011803d813201fc01e40558046119c64b8545014a05e201fc01900a600dc02d801d071e2c6c62d803b004e0684021803f10b9010e19082a5026634c201fc019071e014c58d803b004e06840198015167a00741038813017e131c035886504fa015200ec01900a600740818321054a00dc02d803f1976009c2c48c5a807f0074029803104f200940288070806f00340278b1b00a1007600e84c708f600fc2d6803700320ecc26184c710ea218405f802300a6076c120886909ea14cc19b80cd03fe2114021804f011a016c01482110815010e03087d5046a09f402d8c0f00d500fe00c801d098e11ec26180bf0b2a014c42888590b56215c59f83b30b1e076c120829510a614cc19b88490cda302c0b486a30d3a18ec302835901ca01ac13e87d2806f16bc2d684c710dd007600e85af008600dc2028407101a217c43382070982033419b886c806f00642d685af00a6218423d881110de081c1d980cd0216100c5ad8869066e21d200ec01900a6010c06a8595004620244288063009e025c03480e9006a00dc00e847b10b216ac59f83b3021601fc5ad85110991007600c805310a2018c027805b012e1654011803900f605e40ca8849080e21542d3803f019e163c2818295003a215a021c071002a01b402f8207008501b63e580611015001e029800680a30054026c0a3001501060ee8a88807b0234038400b8072002c4f5403182060c8a014c02300a603a464c805a804b040c014401f809a0362005c9f3004a27c400589ed07320d5c1948015070200644f7801f13ea27c402983b313ee02c4693401f93e2104c4fa84cd00a606844fb859708fe15ec3c58bfd179e0814039400b93e600944f8801513ea0e7c26680ed0956002c4f2801f0cf2190c273859713ed002e4fa80ed096612d406b89f3004a27c4028890f002a008c029816507d60fc407f89e900620e3424384bd097206844fb83210b2e0c34059800b010500c64f481d5099a0e7c1c0832913de03ec2098bb917fa19fc03c8b2d000a022c0bd89da804b00f4002807900da03e44f68357090a243c07180250652005401189f5073600644f98095162e0e042668031082e18fc4f28027048618c402089e90676123c0834095803227ba02cc059012a015a053c7cf00c20112052c053009e025c01b808f00b50286138818100d5027e41b805f0fbd01d64f380751541021e01b808700d1025e029804f012d026e027803500b6025c047c069046a002202ec05d01ed011e02e804680d701740d9400980d60022034c069001101c60388008811b06c40044087835e0022033c06700110216078800880ff03d400440338066002201ac035001100de01b8008809f013c004407d841a01da001c0a90005001e00381a080f71514061407785da2a92036c0a3002901ae027806a80d3013c036404b93ce27cc0e889e4805309dc1914015800213b400a80cd014200a407e8c171536295c5508a8903ea2a92014c001014203b403b819f0046014402980e90242035c1f8825700960a2c259802901d602dc0344029800213b45538aa1000203e401489e700eb048c52b4029800202340a38aa31552033405a802880ab017403180610fb21f2c3ea82290b5a1f4a025c00100ee03b40cf802300a2014c074812101ae0fc412b84ed01f20054046801b03d2163c554884d0642155423340158002014402980e900ee0254011808d01ae326406d848d024203e427683eb0aaa2aa442680ff0b1e005419080b2802b0004276802300ee014404a808d01ae036c246812107d603fc2c7805301d232645cc8085013600540b980a0802b000427681cd00a9000e00a80a70219000603a8003071e343400c80cd15520c8462781cd0b1e02bc000804b008b011420384c70149001e047800680eb01d44f340038006295a03ac00314ae006454f8aa500f6017450780cd06ae01d4012807d00fe170c2e48b2d155203845518485154e021c06581c280fb03341ab807500fa049c04f8a9b1546104c0fd8a89165618bc0e18aa680ff253c066838300ea008c112807f1536072c0ee80c7151200145d38417154e123c0e1862f01a1027e089809f00f9000e00180ac816321346338064815b00645504003819a000c025c357153d000e21680ad004e000c55180cd004a104c025847f1551012e06683c30162060c0918a9b182e279a001c0cd175a18cc596862f0c7202b419a8aa300062a7c00283990096332a066c039153902963f0883a8103020431b80a4800303340004087810e0002003c0070001039e073800081ff03fc000410d831e0002083c1770001040e081800081fb122c00040f98756000206ac0d5000103b6403800081d3315400040e382ae000206ec1c50001035e574800081a7054400040af9846000204fc699000102665db8000812f025c000405980b2000204ac1f10001024e049800080df07cc000404f809e0002032c0990001016e04a800080af2c6400040538752) (ReplayFast.packedGroup 5 0x16c002809100d603a462c8c5b008600541c780070406081404f80490b4a20ca007c00f0032000c004801b00220504571802700b2000c0e5800900a6005c00e803700b5007603780030396014c02c80050012024c0488c59006200a41728179046614e4205401780a6025c0328015012201ac0fc401180b2000c0e580050012014c00d80dd051601bc044812f0022071c1bc80171942016a00bc0030012006c14581cb00b203740378053000a022409780110072024c080801f0042011c0224011800600240028053002e004402d801d003f00ac01280c904e20c5427a8232803b01440344005800a002600181cb167a014404340058032000c0e5803900a600241c78b1b001a00cc01d858f00b6005460b8147000a01dc0e88a8d1522007c52a40098012000c00e804100ed00760e780028013012c001c019005e00241c78b3b005a02f405c805315c20684001801d03ca163c190803b00da00545cc823b00b2028403a402d803200bc1c780af00a62b840d08009000600740f2858f064200ec0368015007a0204030802d009200fc0798062807f01e43ee403d880e1004062402f8012003e028806c8013007400481e500a2021c00c8053003a00240f2805100aa00fc01e804f00b6025c007802300b206dc0da81b9005e15140bc807b05be01c40a0827f01a500be029805501660064029804f01d2016c01c8045004a0ecc04680df005200bc205817d01820eec08282de805f013c033802f18b10116029804f00b6025c011803900e201fc66f8210807b014c058400f8032009c00c8039007a06ec02f836b00a6002400e82c705b607940118051009e025c02d80e9011e003c087810d18b2036c03884c7081500f60298009003a0794011805f00a2025c039802b0079002600c858f0012014c01f80b0801300fc00e800900a2021c0f4400980320c8401c838f00ba0024263808b173212f405780ed005a01141ab808280130174190801d01660204004808b002a01d6024802d803200b45578bb3159d012603a80488013006401c800906ae2e6425f80ed01072b145568a8f14ba07d40554063817e2e64035400980a6002202ec321003a014c04280b30102020c02e8009809e00cc02d80e9001220ac62c810500c5017600c803909020c84029806115762aac2bf87dd01aa09f402e4083803200e424083210106022a042c039098e0214045c03300d1021600c84810642020e55d8aab0afe012203cc7e70b5a1f9203ac207030e2102039c01904ba06e40774063812e0ecc0dc80e680bf0064031403f8032009a00ec053007e014400e80558062009413c8070803b0064029801d007e)) (q (ReplayFast.packedGroup 3 0x4002800f001a02740084015801600045cc804c80170054051800b003200145cc80fd001a006c0088109002d0076011808e8007000c554401980060064569401b8072000c56140178006299a008c00315bd003e0018aca801b000c54c40098006258a003c05300b5001656e8003800600240e5800f1636316c0198015000a04cc03e40058032014c00181cb001e2c6c006805b0076009c0028009021a036c008809118b6050c021817905ba0a341c78057037e039c21583bb01d2316400384090072059c019805900d60054101820500ee029c26b882e80230064004800f0006072c58d803300b200ec0138053001a) (q (ReplayFast.packedGroup 1 0x404340038002001c01a80190006006c00880170786004c0024007801e001c00080090039001e0058006801f000404b400b809e000600d80150016) (ReplayFast.packedGroup 0 0x3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19295 : (runProg 6 (evenMask 217) (s19295,get4 s19295 0) p19295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h104 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19295 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5156 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1212,(R Z6956 u118 118),Z1212,Z1212⟩,(R u108 Z2261 108),Z3551⟩,⟨⟨Z290,Z5512,Z290,Z290⟩,⟨(R u91 Z1430 91),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3816⟩,⟨⟨Z645,Z6006,Z645,Z645⟩,⟨(R u91 Z1592 91),(R Z7696 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2938 121),Z4232⟩,⟨⟨Z920,Z6512,Z920,Z920⟩,(R u37 Z1911 37),Z3178,(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5340,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1345,(R Z7056 u88 88),Z1345,Z1345⟩,(R u101 Z2311 101),Z3603⟩,⟨⟨(R u8 Z359 8),Z5574,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1507,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1507,Z1507⟩,(R u116 Z2581 116),Z3861⟩,⟨⟨Z688,(R Z6098 u128 128),Z688,Z688⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u57 Z2954 57),Z4308⟩,⟨⟨Z989,(R (R Z6733 u16 16) u80 80),Z989,Z989⟩,(R u37 Z1973 37),(R Z3260 u128 128),Z4640⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R Z7093 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2354,Z3665⟩,⟨⟨Z507,Z5737,Z507,Z507⟩,⟨Z1532,(R (R (R Z7451 u16 16) u80 80) u119 119),Z1532,Z1532⟩,(R u120 (R u116 Z2684 116) 120),Z4064⟩,⟨⟨(R Z719 u80 80),Z6196,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1760 u100 100),(R u57 (R u27 Z3014 27) 57),Z4412⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6801,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2126,Z3341,Z4728⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5470 u100 100),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u27 Z1398 27),(R (R Z7197 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2383,Z3750⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5851,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1550,(R Z7501 u88 88),Z1550,Z1550⟩,Z2778,Z4140⟩,⟨⟨(R Z774 u80 80),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u37 Z1883 37),(R u121 Z3136 121),Z4492⟩,⟨⟨(R u85 Z1126 85),(R (R Z6917 u16 16) u80 80),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2168,Z3437,(R Z5019 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5316,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1223 u56 56),(R (R Z6979 u88 88) u118 118),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u108 (R Z2271 u100 100) 108),Z3569⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5526,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1475 85),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u57 Z2490 57),Z3822⟩,⟨⟨(R Z665 u69 69),(R Z6026 u128 128),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1606,(R u121 Z2942 121),Z4256⟩,⟨⟨Z930,(R Z6566 u128 128),Z930,Z930⟩,(R u37 Z1915 37),Z3203,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1351,(R (R Z7071 u16 16) u80 80),Z1351,Z1351⟩,(R u101 Z2322 101),Z3616⟩,⟨⟨(R u65 Z437 65),Z5606,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1513,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z1513,Z1513⟩,(R Z2592 u118 118),Z3866⟩,⟨⟨(R Z694 u16 16),(R (R Z6112 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2974 121),Z4328⟩,⟨⟨(R Z1014 u52 52),(R (R Z6764 u16 16) u80 80),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u104 (R u101 Z1988 101) 104),Z3268,Z4656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1383 91),Z7140,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2367,Z3707⟩,⟨⟨Z511,Z5751,Z511,Z511⟩,⟨Z1536,(R (R (R Z7458 u16 16) u80 80) u118 118),Z1536,Z1536⟩,(R u116 (R Z2697 u100 100) 116),Z4080⟩,⟨⟨Z739,(R (R Z6236 u16 16) u80 80),Z739,Z739⟩,Z1773,(R u121 (R u91 Z3040 91) 121),Z4428⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z6824 u88 88),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2140 u44 44),Z3376,Z4919⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5478,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1402 27),Z7205,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2403,Z3757⟩,⟨⟨Z593,Z5954,Z593,Z593⟩,⟨(R u27 Z1558 27),(R Z7519 u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2829 u56 56),Z4164⟩,⟨⟨Z883,Z6362,Z883,Z883⟩,(R u101 Z1890 101),(R u121 Z3143 121),(R Z4516 u100 100)⟩,⟨⟨(R (R Z1147 u88 88) u118 118),(R (R Z6935 u16 16) u80 80),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R Z2195 u44 44),Z3446,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7037,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2276,Z3575⟩,⟨⟨Z326,Z5539,Z326,Z326⟩,⟨(R u85 Z1487 85),(R (R Z7405 u16 16) u80 80),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2547,Z3830⟩,⟨⟨(R Z670 u69 69),Z6046,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1628,Z2946,(R Z4276 u100 100)⟩,⟨⟨Z934,(R (R Z6702 u118 118) u119 119),Z934,Z934⟩,(R u101 Z1936 101),(R Z3209 u118 118),Z4596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5368,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1356,(R (R Z7077 u16 16) u80 80),Z1356,Z1356⟩,Z2339,Z3635⟩,⟨⟨Z472,(R Z5671 u100 100),Z472,Z472⟩,⟨Z1519,(R (R Z7439 u16 16) u80 80),Z1519,Z1519⟩,(R Z2619 u52 52),Z3879⟩,⟨⟨Z704,Z6130,Z704,Z704⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2978 121),Z4364⟩,⟨⟨(R u116 Z1035 116),(R (R Z6783 u16 16) u80 80),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u120 (R u104 Z2045 104) 120),Z3276,Z4676⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5454 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1388 91),Z7178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2374,Z3715⟩,⟨⟨(R u91 Z541 91),(R Z5771 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1541,(R (R (R Z7477 u16 16) u80 80) u119 119),Z1541,Z1541⟩,(R u101 (R u85 Z2746 85) 101),Z4100⟩,⟨⟨Z764,(R (R Z6306 u16 16) u80 80),Z764,Z764⟩,(R Z1813 u100 100),(R (R Z3076 u44 44) u52 52),Z4448⟩,⟨⟨Z1108,Z6843,Z1108,Z1108⟩,(R u108 Z2145 108),Z3384,Z4951⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z5492,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u91 Z1422 91),(R (R Z7293 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2418,Z3780⟩,⟨⟨(R u108 Z606 108),(R (R Z5971 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1566 27),(R Z7633 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z2926 57),Z4188⟩,⟨⟨Z898,(R Z6398 u128 128),Z898,Z898⟩,(R u101 Z1895 101),Z3158,Z4532⟩,⟨⟨(R u85 Z1186 85),(R (R Z6941 u16 16) u80 80),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2205 108),Z3465,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5329,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1324,Z7044,Z1324,Z1324⟩,(R u37 Z2291 37),Z3591⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5553,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1502,(R (R (R Z7410 u16 16) u80 80) u128 128),Z1502,Z1502⟩,(R Z2565 u52 52),Z3854⟩,⟨⟨Z678,Z6078,Z678,Z678⟩,(R Z1632 u16 16),(R u57 Z2950 57),Z4292⟩,⟨⟨(R u27 Z945 27),(R (R Z6716 u16 16) u80 80),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1969 37),Z3220,Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5379 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1365 27),Z7084,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2350,Z3642⟩,⟨⟨Z497,(R Z5716 u100 100),Z497,Z497⟩,⟨Z1528,(R (R Z7444 u16 16) u80 80),Z1528,Z1528⟩,(R u120 (R u116 Z2674 116) 120),Z3930⟩,⟨⟨Z714,(R Z6166 u128 128),Z714,Z714⟩,Z1734,(R u121 Z2982 121),(R Z4384 u100 100)⟩,⟨⟨(R u85 Z1072 85),(R (R (R Z6790 u16 16) u80 80) u118 118),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u121 Z2093 121),(R Z3288 u56 56),Z4700⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5461,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R (R Z7191 u16 16) u80 80),Z1394,Z1394⟩,Z2379,Z3743⟩,⟨⟨(R u91 Z555 91),(R Z5786 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1545,(R (R (R Z7482 u16 16) u80 80) u128 128),Z1545,Z1545⟩,(R Z2774 u56 56),Z4124⟩,⟨⟨Z770,(R (R (R Z6338 u16 16) u80 80) u118 118),Z770,Z770⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u57 Z3106 57),Z4472⟩,⟨⟨Z1112,(R (R Z6886 u16 16) u80 80),Z1112,Z1112⟩,(R u108 Z2156 108),Z3432,Z4965⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5506,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1426 91),(R (R Z7301 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2432,Z3810⟩,⟨⟨Z621,Z5986,Z621,Z621⟩,⟨(R u91 Z1585 91),(R (R Z7675 u88 88) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2933 121),(R Z4216 u100 100)⟩,⟨⟨Z905,Z6493,Z905,Z905⟩,(R u101 Z1901 101),Z3170,Z4548⟩,⟨⟨(R u8 Z1204 8),(R Z6947 u88 88),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u108 Z2253 108),Z3508,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5193,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u8 Z1213 8),(R Z6971 u88 88),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u108 Z2262 108),Z3563⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5515,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1447,(R Z7337 u88 88),Z1447,Z1447⟩,(R u104 Z2463 104),Z3817⟩,⟨⟨Z647,Z6010,Z647,Z647⟩,⟨(R u91 Z1596 91),Z7735,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2939 121),Z4244⟩,⟨⟨Z922,(R Z6526 u119 119),Z922,Z922⟩,(R u37 Z1912 37),Z3180,(R Z4568 u100 100)⟩⟩,⟨⟨⟨Z35,Z5341,Z35,Z35⟩,⟨Z1347,Z7059,Z1347,Z1347⟩,(R u101 Z2316 101),Z3604⟩,⟨⟨(R u8 Z365 8),Z5575,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1510,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1510,Z1510⟩,(R u116 Z2582 116),Z3862⟩,⟨⟨Z689,(R (R Z6109 u16 16) u80 80),Z689,Z689⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u57 Z2955 57),Z4312⟩,⟨⟨Z1001,(R Z6736 u88 88),Z1001,Z1001⟩,(R u37 Z1974 37),(R (R Z3262 u119 119) u128 128),Z4644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5417,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1380 91),(R Z7113 u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2355,Z3666⟩,⟨⟨Z508,Z5741,Z508,Z508⟩,⟨Z1533,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1533,Z1533⟩,(R u120 (R u116 Z2686 116) 120),Z4068⟩,⟨⟨(R Z720 u80 80),(R Z6222 u118 118),(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1761 u100 100),(R u57 (R u27 Z3015 27) 57),Z4416⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z6819 u88 88),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2135,Z3372,Z4732⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5471 u100 100),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u27 Z1399 27),(R (R (R Z7199 u16 16) u80 80) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2388,Z3752⟩,⟨⟨(R Z589 u44 44),Z5852,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1551,(R Z7502 u88 88),Z1551,Z1551⟩,(R Z2779 u56 56),Z4144⟩,⟨⟨(R Z775 u80 80),(R (R (R Z6348 u16 16) u80 80) u128 128),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u37 Z1885 37),(R u121 Z3137 121),Z4504⟩,⟨⟨(R u85 Z1127 85),Z6922,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2170,Z3439,(R Z5020 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5317 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6982,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 (R Z2273 u100 100) 108),Z3570⟩,⟨⟨(R Z298 u69 69),(R Z5532 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z7400 u16 16) u80 80),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u121 Z2525 121),Z3823⟩,⟨⟨(R Z666 u69 69),Z6030,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1617,(R u121 Z2943 121),Z4260⟩,⟨⟨Z931,(R Z6598 u128 128),Z931,Z931⟩,(R u104 (R u101 Z1932 101) 104),(R (R Z3205 u118 118) u128 128),(R Z4585 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5361,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1352,(R (R Z7072 u16 16) u80 80),Z1352,Z1352⟩,Z2325,Z3619⟩,⟨⟨(R u65 Z450 65),(R Z5616 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1514,(R (R Z7434 u16 16) u80 80),Z1514,Z1514⟩,Z2594,Z3868⟩,⟨⟨(R Z695 u16 16),Z6114,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2975 121),(R Z4332 u100 100)⟩,⟨⟨(R u116 Z1025 116),(R (R Z6779 u16 16) u80 80),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1995 101),Z3270,Z4664⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5441,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),(R (R Z7170 u118 118) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2368,Z3708⟩,⟨⟨(R u27 Z518 27),Z5752,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1537,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1537,Z1537⟩,Z2700,(R Z4084 u100 100)⟩,⟨⟨(R Z749 u16 16),(R (R Z6294 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1775,(R u121 (R u91 Z3041 91) 121),(R Z4432 u100 100)⟩,⟨⟨Z1095,(R (R Z6826 u88 88) u118 118),Z1095,Z1095⟩,(R Z2141 u44 44),Z3378,Z4937⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5480,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u27 Z1403 27),Z7238,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2406,Z3762⟩,⟨⟨(R u108 Z595 108),Z5958,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1559 27),Z7525,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2830 u56 56),Z4168⟩,⟨⟨Z892,Z6366,Z892,Z892⟩,(R u101 Z1891 101),(R u121 Z3144 121),Z4520⟩,⟨⟨Z1148,(R (R Z6936 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2198 108),Z3449,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7038 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2278 37),Z3578⟩,⟨⟨Z343,Z5540,Z343,Z343⟩,⟨Z1496,(R (R Z7406 u16 16) u80 80),Z1496,Z1496⟩,Z2548,Z3833⟩,⟨⟨Z671,(R Z6054 u88 88),Z671,Z671⟩,(R Z1629 u16 16),(R u57 Z2947 57),Z4280⟩,⟨⟨Z935,(R (R Z6704 u118 118) u119 119),Z935,Z935⟩,(R u101 Z1938 101),(R (R Z3210 u118 118) u128 128),Z4600⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5370,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1357,(R (R (R Z7079 u16 16) u80 80) u118 118),Z1357,Z1357⟩,Z2342,Z3637⟩,⟨⟨Z475,Z5696,Z475,Z475⟩,⟨Z1524,(R (R (R Z7441 u16 16) u80 80) u118 118),Z1524,Z1524⟩,(R u116 Z2623 116),Z3881⟩,⟨⟨Z705,Z6146,Z705,Z705⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2979 121),Z4368⟩,⟨⟨(R Z1036 u88 88),(R (R Z6784 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u120 (R u104 Z2051 104) 120),Z3277,Z4684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5455,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1389 91),Z7179,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2376,Z3716⟩,⟨⟨(R u91 Z544 91),(R Z5773 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1542,(R (R (R Z7478 u16 16) u80 80) u128 128),Z1542,Z1542⟩,Z2758,Z4112⟩,⟨⟨Z765,(R (R Z6310 u16 16) u80 80),Z765,Z765⟩,(R Z1814 u100 100),(R (R Z3077 u44 44) u52 52),Z4460⟩,⟨⟨Z1109,Z6851,Z1109,Z1109⟩,Z2148,Z3388,Z4955⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z5493,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u91 Z1423 91),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2427,Z3783⟩,⟨⟨(R u108 Z607 108),(R (R Z5972 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1570 27),(R (R Z7640 u88 88) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2929 57),Z4192⟩,⟨⟨Z901,(R Z6454 u88 88),Z901,Z901⟩,(R u101 Z1896 101),Z3160,Z4536⟩,⟨⟨(R u85 Z1188 85),(R (R (R Z6943 u16 16) u80 80) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2222,Z3491,(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z7048,Z1329,Z1329⟩,(R u101 Z2304 101),Z3593⟩,⟨⟨(R Z352 u69 69),Z5556,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1503,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1503,Z1503⟩,(R u116 Z2570 116),Z3858⟩,⟨⟨Z679,Z6082,Z679,Z679⟩,(R (R Z1653 u80 80) u88 88),(R u57 Z2951 57),Z4296⟩,⟨⟨(R u27 Z954 27),(R Z6719 u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1970 37),Z3221,Z4620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5380 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1372 27),Z7085,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2351,Z3656⟩,⟨⟨Z501,Z5724,Z501,Z501⟩,⟨Z1529,(R (R Z7447 u16 16) u80 80),Z1529,Z1529⟩,(R u116 Z2677 116),Z4052⟩,⟨⟨Z715,(R (R Z6174 u16 16) u80 80),Z715,Z715⟩,Z1735,Z2998,Z4388⟩,⟨⟨(R u85 Z1073 85),(R (R (R Z6791 u16 16) u80 80) u119 119),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u121 Z2096 121),Z3327,Z4704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1395 27),(R (R Z7192 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2380,Z3746⟩,⟨⟨(R u91 Z557 91),(R Z5787 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1546,(R (R (R (R Z7486 u16 16) u80 80) u118 118) u119 119),Z1546,Z1546⟩,(R Z2775 u56 56),Z4128⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6340 u16 16) u80 80) u118 118),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 Z1874 37),(R u57 Z3112 57),(R Z4476 u100 100)⟩,⟨⟨Z1113,(R (R Z6902 u16 16) u80 80),Z1113,Z1113⟩,(R u108 Z2157 108),Z3433,(R Z5002 u100 100)⟩⟩,⟨⟨⟨Z247,Z5507,Z247,Z247⟩,⟨(R u91 Z1427 91),(R (R Z7302 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2434,Z3811⟩,⟨⟨Z630,Z5990,Z630,Z630⟩,⟨(R u91 Z1586 91),(R (R Z7676 u88 88) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2934 121),Z4220⟩,⟨⟨Z906,Z6494,Z906,Z906⟩,(R u101 (R Z1904 u69 69) 101),Z3172,Z4552⟩,⟨⟨Z1206,Z6948,Z1206,Z1206⟩,(R u108 Z2255 108),Z3512,Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5276 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u8 Z1215 8),(R Z6972 u88 88),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u108 Z2265 108),Z3564⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5521,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1469 u21 21),Z7343,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u108 (R u104 Z2466 104) 108),Z3818⟩,⟨⟨Z648,(R Z6018 u118 118),Z648,Z648⟩,⟨(R u91 Z1597 91),(R Z7738 u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2940 121),Z4248⟩,⟨⟨Z926,Z6546,Z926,Z926⟩,(R u37 Z1913 37),Z3181,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5346,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,(R (R Z7068 u16 16) u80 80),Z1348,Z1348⟩,(R u101 Z2317 101),Z3613⟩,⟨⟨(R u1 Z411 1),Z5576,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1511,(R (R (R (R Z7431 u16 16) u80 80) u88 88) u118 118),Z1511,Z1511⟩,(R u116 Z2583 116),Z3863⟩,⟨⟨Z690,(R (R Z6110 u16 16) u80 80),Z690,Z690⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u57 Z2956 57),Z4316⟩,⟨⟨(R Z1011 u52 52),(R (R Z6749 u16 16) u80 80),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u104 (R u101 Z1985 101) 104),Z3265,Z4648⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5428,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1381 91),(R (R Z7115 u88 88) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2356,Z3668⟩,⟨⟨Z509,Z5742,Z509,Z509⟩,⟨Z1534,(R (R Z7455 u16 16) u80 80),Z1534,Z1534⟩,(R u116 Z2688 116),Z4072⟩,⟨⟨(R Z723 u80 80),(R Z6226 u119 119),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1763,(R u121 (R u91 Z3029 91) 121),Z4420⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z6820 u88 88),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R Z2138 u44 44),Z3373,Z4905⟩⟩,⟨⟨⟨Z161,(R Z5472 u100 100),Z161,Z161⟩,⟨(R u27 Z1400 27),(R (R (R Z7200 u16 16) u80 80) u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2389,Z3754⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5868,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1552,(R (R Z7509 u88 88) u118 118),Z1552,Z1552⟩,Z2824,Z4148⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6354 u88 88),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1888 37),(R u121 Z3138 121),Z4508⟩,⟨⟨(R u85 Z1129 85),(R (R Z6932 u16 16) u80 80),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2193 u44 44),Z3441,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6995,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 (R Z2274 u100 100) 108),Z3572⟩,⟨⟨Z300,Z5534,Z300,Z300⟩,⟨(R u85 Z1482 85),(R (R Z7401 u16 16) u80 80),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2537,Z3824⟩,⟨⟨(R Z668 u69 69),(R (R Z6042 u16 16) u80 80),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1621,(R u121 Z2944 121),Z4264⟩,⟨⟨Z932,(R Z6662 u118 118),Z932,Z932⟩,(R u104 (R u101 Z1933 101) 104),(R (R Z3206 u118 118) u128 128),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5363 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1354,(R (R Z7073 u16 16) u80 80),Z1354,Z1354⟩,Z2329,Z3620⟩,⟨⟨Z459,Z5641,Z459,Z459⟩,⟨Z1515,(R (R Z7435 u16 16) u80 80),Z1515,Z1515⟩,(R Z2616 u52 52),Z3874⟩,⟨⟨Z702,(R Z6122 u88 88),Z702,Z702⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2976 121),Z4348⟩,⟨⟨(R u116 Z1030 116),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1997 101),Z3271,Z4668⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1385 91),(R (R Z7171 u118 118) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2369,Z3712⟩,⟨⟨(R u27 Z522 27),(R Z5760 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1538,(R (R Z7474 u16 16) u80 80),Z1538,Z1538⟩,(R u37 Z2703 37),Z4088⟩,⟨⟨Z761,(R (R (R Z6302 u16 16) u80 80) u88 88),Z761,Z761⟩,Z1787,(R (R Z3073 u44 44) u52 52),Z4436⟩,⟨⟨Z1106,(R (R Z6827 u88 88) u119 119),Z1106,Z1106⟩,(R Z2143 u44 44),Z3380,Z4941⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5488,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u27 Z1404 27),Z7248,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2414,Z3763⟩,⟨⟨(R u108 Z600 108),(R (R Z5969 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1560 27),(R Z7528 u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2917 57),Z4180⟩,⟨⟨Z894,(R Z6390 u118 118),Z894,Z894⟩,(R u101 Z1892 101),(R u121 Z3150 121),Z4524⟩,⟨⟨Z1154,(R (R Z6937 u16 16) u80 80),Z1154,Z1154⟩,(R u108 Z2201 108),Z3456,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7039,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u37 Z2284 37),Z3579⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5541,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1500,(R (R (R Z7408 u16 16) u80 80) u118 118),Z1500,Z1500⟩,Z2560,Z3835⟩,⟨⟨Z676,Z6062,Z676,Z676⟩,(R Z1630 u16 16),(R u57 Z2948 57),Z4284⟩,⟨⟨Z936,(R (R Z6706 u118 118) u128 128),Z936,Z936⟩,(R u101 Z1940 101),Z3211,Z4604⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5371,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R (R (R Z7080 u16 16) u80 80) u119 119),Z1358,Z1358⟩,Z2345,Z3639⟩,⟨⟨Z478,(R Z5714 u100 100),Z478,Z478⟩,⟨Z1526,(R (R (R Z7442 u16 16) u80 80) u119 119),Z1526,Z1526⟩,(R u116 Z2630 116),Z3887⟩,⟨⟨Z706,(R Z6158 u118 118),Z706,Z706⟩,Z1712,(R u121 Z2980 121),Z4372⟩,⟨⟨(R u85 Z1069 85),(R (R Z6787 u16 16) u80 80),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u104 (R (R Z2059 u72 72) u100 100) 104),Z3280,Z4688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5457,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1392 91),(R (R Z7188 u16 16) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2377,Z3722⟩,⟨⟨(R u91 Z546 91),(R Z5778 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1543,(R (R (R Z7480 u16 16) u80 80) u118 118),Z1543,Z1543⟩,Z2770,Z4116⟩,⟨⟨Z766,(R (R Z6326 u16 16) u80 80),Z766,Z766⟩,(R Z1815 u100 100),(R u116 (R u108 Z3098 108) 116),Z4464⟩,⟨⟨Z1110,(R Z6854 u119 119),Z1110,Z1110⟩,(R u108 Z2154 108),Z3390,Z4963⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5496,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1424 91),(R (R Z7297 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2429,Z3784⟩,⟨⟨(R u108 Z611 108),Z5974,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1580 91),(R Z7646 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2930 121),Z4204⟩,⟨⟨Z903,(R (R Z6482 u88 88) u118 118),Z903,Z903⟩,(R u101 Z1898 101),Z3167,Z4544⟩,⟨⟨(R (R Z1199 u88 88) u119 119),(R (R (R Z6944 u16 16) u80 80) u119 119),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u108 Z2250 108),Z3495,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5338,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R (R Z7053 u16 16) u80 80),Z1330,Z1330⟩,(R u101 Z2307 101),Z3595⟩,⟨⟨(R u8 Z354 8),Z5557,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1504,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1504,Z1504⟩,(R u116 Z2571 116),Z3859⟩,⟨⟨Z680,(R Z6090 u118 118),Z680,Z680⟩,(R (R Z1654 u88 88) u128 128),(R u57 Z2952 57),Z4304⟩,⟨⟨(R u91 Z967 91),Z6721,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1971 37),(R (R Z3258 u119 119) u128 128),Z4624⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5381 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1377 27),Z7089,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2352,Z3661⟩,⟨⟨Z504,Z5735,Z504,Z504⟩,⟨Z1530,(R (R Z7448 u16 16) u80 80),Z1530,Z1530⟩,(R u120 (R u116 Z2678 116) 120),Z4056⟩,⟨⟨Z716,Z6190,Z716,Z716⟩,Z1737,(R u57 (R u27 Z3003 27) 57),Z4396⟩,⟨⟨(R u85 Z1077 85),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2112,Z3337,Z4708⟩⟩,⟨⟨⟨Z141,Z5463,Z141,Z141⟩,⟨(R u27 Z1396 27),(R (R Z7193 u16 16) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2381,Z3747⟩,⟨⟨Z565,(R Z5788 u100 100),Z565,Z565⟩,⟨Z1548,(R (R (R (R Z7487 u16 16) u80 80) u118 118) u128 128),Z1548,Z1548⟩,(R Z2776 u56 56),Z4132⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6342 u16 16) u80 80) u119 119),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 Z1875 37),(R u57 Z3118 57),Z4480⟩,⟨⟨Z1114,Z6907,Z1114,Z1114⟩,(R u108 Z2158 108),Z3434,Z5010⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5508,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1428 91),(R (R (R Z7304 u16 16) u80 80) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2435,Z3813⟩,⟨⟨Z634,Z5993,Z634,Z634⟩,⟨(R u91 Z1590 91),Z7688,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2935 121),Z4224⟩,⟨⟨Z909,Z6495,Z909,Z909⟩,Z1905,Z3173,(R Z4556 u100 100)⟩,⟨⟨(R u8 Z1207 8),Z6949,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u108 Z2256 108),Z3514,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5314,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u8 Z1218 8),(R Z6976 u88 88),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2268 108),Z3568⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5523,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1470,Z7356,Z1470,Z1470⟩,(R u108 (R u104 Z2472 104) 108),Z3820⟩,⟨⟨Z657,(R Z6022 u119 119),Z657,Z657⟩,⟨(R u91 Z1598 91),(R Z7756 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2941 121),Z4252⟩,⟨⟨Z927,(R Z6562 u119 119),Z927,Z927⟩,(R u37 Z1914 37),Z3194,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1350,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1350,Z1350⟩,(R u101 Z2320 101),Z3615⟩,⟨⟨(R u65 Z434 65),Z5599,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1512,(R (R (R (R Z7432 u16 16) u80 80) u88 88) u119 119),Z1512,Z1512⟩,Z2587,Z3864⟩,⟨⟨Z691,(R (R Z6111 u16 16) u80 80),Z691,Z691⟩,Z1659,(R u121 Z2973 121),Z4320⟩,⟨⟨(R Z1013 u52 52),Z6755,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u104 (R u101 Z1986 101) 104),Z3267,Z4652⟩⟩,⟨⟨⟨Z87,Z5431,Z87,Z87⟩,⟨(R u91 Z1382 91),Z7118,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2365,Z3670⟩,⟨⟨Z510,Z5750,Z510,Z510⟩,⟨Z1535,(R (R Z7456 u16 16) u80 80),Z1535,Z1535⟩,(R u120 (R u116 Z2691 116) 120),Z4076⟩,⟨⟨Z724,(R (R Z6234 u16 16) u80 80),Z724,Z724⟩,Z1771,(R u121 (R u91 Z3038 91) 121),Z4424⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z6823 u88 88),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2139 u44 44),Z3375,(R Z4911 u100 100)⟩⟩,⟨⟨⟨Z181,Z5474,Z181,Z181⟩,⟨(R u27 Z1401 27),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2398,Z3756⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5872,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1554 27),Z7512,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2827 u56 56),Z4156⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6358,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1889 101),(R u121 Z3142 121),Z4512⟩,⟨⟨Z1138,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1138,Z1138⟩,(R Z2194 u44 44),Z3443,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7024 u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 (R Z2275 u100 100) 108),Z3574⟩,⟨⟨(R u8 Z308 8),Z5537,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1483,(R (R Z7402 u16 16) u80 80),Z1483,Z1483⟩,Z2541,Z3825⟩,⟨⟨(R Z669 u69 69),(R (R Z6044 u16 16) u80 80),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1627 u16 16),(R u121 Z2945 121),Z4272⟩,⟨⟨Z933,(R Z6670 u128 128),Z933,Z933⟩,(R u104 (R u101 Z1935 101) 104),(R (R Z3208 u118 118) u128 128),Z4592⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5367,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R (R Z7076 u16 16) u80 80),Z1355,Z1355⟩,Z2333,Z3632⟩,⟨⟨Z471,Z5661,Z471,Z471⟩,⟨Z1516,(R (R Z7438 u16 16) u80 80),Z1516,Z1516⟩,(R Z2618 u52 52),Z3875⟩,⟨⟨Z703,Z6126,Z703,Z703⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2977 121),Z4360⟩,⟨⟨(R u116 Z1031 116),(R (R Z6782 u16 16) u80 80),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1999 101),Z3274,Z4672⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1387 91),(R (R Z7173 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2371,Z3713⟩,⟨⟨(R u27 Z531 27),(R Z5767 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1540,(R (R (R Z7476 u16 16) u80 80) u118 118),Z1540,Z1540⟩,(R u101 (R u85 Z2745 85) 101),Z4096⟩,⟨⟨Z763,(R (R (R Z6304 u16 16) u80 80) u88 88),Z763,Z763⟩,(R Z1812 u100 100),(R Z3074 u52 52),Z4444⟩,⟨⟨Z1107,Z6839,Z1107,Z1107⟩,(R u108 Z2144 108),Z3382,Z4950⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5491,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1421 91),Z7251,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2415,Z3776⟩,⟨⟨Z605,(R (R Z5970 u16 16) u80 80),Z605,Z605⟩,⟨(R u27 Z1565 27),(R Z7554 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2924 57),Z4184⟩,⟨⟨Z896,(R Z6394 u119 119),Z896,Z896⟩,(R u101 Z1894 101),Z3155,Z4528⟩,⟨⟨Z1158,(R (R Z6940 u16 16) u80 80),Z1158,Z1158⟩,(R u108 Z2203 108),Z3460,Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z7043,Z1307,Z1307⟩,(R u37 Z2285 37),Z3589⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R Z5550 u100 100),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1501,(R (R (R Z7409 u16 16) u80 80) u119 119),Z1501,Z1501⟩,(R Z2563 u52 52),Z3841⟩,⟨⟨Z677,Z6066,Z677,Z677⟩,(R Z1631 u16 16),(R u57 Z2949 57),Z4288⟩,⟨⟨(R u27 Z941 27),Z6715,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1958,Z3219,Z4612⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5372,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1363 27),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2348,Z3641⟩,⟨⟨Z484,(R Z5715 u100 100),Z484,Z484⟩,⟨Z1527,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1527,Z1527⟩,(R Z2646 u119 119),Z3888⟩,⟨⟨Z707,(R Z6162 u119 119),Z707,Z707⟩,Z1726,(R u121 Z2981 121),Z4380⟩,⟨⟨(R u85 Z1070 85),(R (R Z6788 u16 16) u80 80),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u57 Z2067 57),Z3283,Z4692⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5458,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2378,Z3742⟩,⟨⟨(R u91 Z550 91),(R Z5782 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1544,(R (R (R Z7481 u16 16) u80 80) u119 119),Z1544,Z1544⟩,Z2771,Z4120⟩,⟨⟨Z768,(R (R Z6328 u16 16) u80 80),Z768,Z768⟩,Z1822,Z3105,Z4468⟩,⟨⟨Z1111,Z6885,Z1111,Z1111⟩,(R u108 Z2155 108),Z3415,Z4964⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5498,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1425 91),(R (R Z7298 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2430,Z3792⟩,⟨⟨(R Z612 u80 80),(R Z5982 u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1584 91),(R Z7654 u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2931 121),Z4212⟩,⟨⟨Z904,(R (R Z6486 u88 88) u119 119),Z904,Z904⟩,(R u101 Z1899 101),Z3169,Z4545⟩,⟨⟨Z1202,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1202,Z1202⟩,(R u108 Z2252 108),Z3496,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1344,Z7054,Z1344,Z1344⟩,(R u101 Z2310 101),Z3602⟩,⟨⟨(R u8 Z356 8),Z5558,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1506,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1506,Z1506⟩,Z2577,Z3860⟩,⟨⟨Z681,(R Z6094 u119 119),Z681,Z681⟩,(R (R Z1655 u80 80) u128 128),(R u57 Z2953 57),Z4305⟩,⟨⟨(R u91 Z980 91),(R Z6729 u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1972 37),(R (R Z3259 u119 119) u128 128),Z4628⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5401,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1378 91),(R Z7092 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2353,Z3663⟩,⟨⟨Z506,Z5736,Z506,Z506⟩,⟨Z1531,(R (R (R Z7450 u16 16) u80 80) u118 118),Z1531,Z1531⟩,(R u120 (R u116 Z2680 116) 120),Z4060⟩,⟨⟨Z717,Z6194,Z717,Z717⟩,(R Z1759 u100 100),(R u57 (R u27 Z3012 27) 57),Z4400⟩,⟨⟨(R u85 Z1083 85),Z6797,(R u85 Z1083 85),(R u85 Z1083 85)⟩,Z2117,Z3339,Z4724⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5466 u100 100),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u27 Z1397 27),(R (R Z7196 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2382,Z3749⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5850,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1549,(R (R (R (R Z7488 u16 16) u80 80) u119 119) u128 128),Z1549,Z1549⟩,(R Z2777 u56 56),Z4136⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6344 u16 16) u80 80) u119 119),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 Z1876 37),(R u121 Z3132 121),Z4488⟩,⟨⟨Z1115,Z6911,Z1115,Z1115⟩,(R u108 Z2159 108),Z3436,Z5011⟩⟩,⟨⟨⟨Z272,Z5510,Z272,Z272⟩,⟨(R u91 Z1429 91),(R (R (R Z7305 u16 16) u80 80) u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2438,Z3814⟩,⟨⟨Z640,Z5994,Z640,Z640⟩,⟨(R u91 Z1591 91),Z7691,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2936 121),Z4228⟩,⟨⟨Z914,Z6510,Z914,Z914⟩,(R u37 Z1910 37),Z3174,(R Z4560 u100 100)⟩,⟨⟨(R u8 Z1209 8),Z6953,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u108 Z2259 108),Z3515,(R Z5155 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19295 ok19295)
