import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700928) (lf 8781650062872800903194) (lf 57349)) (node (lf 1035923583082487942) (lf 131952938606636) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 141300197728417) (lf 1080990365681238056) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 76974941405192) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 97316510998665) (lf 3195197) (lf 1062946276331012144) (lf 97316510998665)) (node (lf 35737416622121) (lf 1144030866671910996) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 138554572865660) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 1062924286098538504) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12416458905) (lf 3178861) (lf 130849266335814) (lf 12416458905)) (node (lf 2023575) (lf 109963243552820) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 129754385711212) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 999906878811783236) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365592731) (lf 878294296514854936) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 8264898035527627112476) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451415) (lf 96761721282608) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653533) (lf 1153029265336860686) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 8707709967489032486944) (lf 4764803079)) (node (lf 12550791341) (lf 954870335466537012) (lf 12550791341) (lf 12550791341)) (node (lf 1614019) (lf 1080981569856520236) (lf 1614019) (lf 1614019)) (node (lf 8120999977) (lf 1071931485486956552) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161240211) (lf 3162439) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 132504104607917) (lf 1035953271707844708) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1117024664419237990) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 107761535320078) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983818403986) (lf 3375481) (lf 1071978764487606352) (lf 981886983818403986)) (node (lf 16711622837) (lf 125357748519012) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 107764152565774) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114361) (lf 1062970467734618204) (lf 16712114361) (lf 16712114361))) (node (node (lf 53330676293661) (lf 878296495806578716) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 7084387479601361141788) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918370892693662) (lf 990895284127760444) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747998) (lf 1062971565098647566) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 92918464454791) (lf 3490079) (lf 990879885126402080) (lf 92918464454791)) (node (lf 1941677) (lf 1116999922454822970) (lf 1941677) (lf 1941677)) (node (lf 12027736546106338197510) (lf 1080987067951611956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 8191075019440519381000) (lf 1958123) (lf 1958123))) (node (node (lf 5838725143) (lf 3342673) (lf 8191345264005464424508) (lf 5838725143)) (node (lf 1482931) (lf 711654512695427100) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 1062947927477813256) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 1062934183850901530) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 3383707) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 1144037460319125600) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 806241100657721370) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 1153006175592333326) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938201) (lf 878297595452440606) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 8412679153700431380508) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 1071964470836232243) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841401) (lf 8117360110635189665818) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 95118293082253) (lf 3424565) (lf 846773492338098224) (lf 95118293082253)) (node (lf 34637904994319) (lf 123158725681248) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695939) (lf 1117024661869101120) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 9445579717244617195528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038683667218440) (lf 3342685) (lf 990899676335702084) (lf 1261038683667218440)) (node (lf 466967) (lf 131951999713310) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 135802303643708) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 96766419140656) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 107214867136570) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 1080987066072563736) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492372788973043740) (lf 882803943993278496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 1062946276330831886) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15369412777) (lf 1008913530189774888) (lf 15369412777) (lf 15369412777)) (node (lf 70922862567473) (lf 8486276979910565527582) (lf 70922862567473) (lf 70922862567473)) (node (lf 1053968771944571074) (lf 130853897093200) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141304359002305) (lf 8781532969282489057306) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 7231916398394055458848) (lf 90119)) (node (lf 3825606697) (lf 1144021519279570988) (lf 3825606697) (lf 3825606697)) (node (lf 141300197630113) (lf 8264952087519248678956) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927751) (lf 1071933686255829000) (lf 7449927751) (lf 7449927751))) (node (node (lf 96766755176584) (lf 3350935) (lf 999895880608383024) (lf 96766755176584)) (node (lf 1369129474381430824) (lf 131955758227542) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449731143) (lf 8486511196778003169364) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 8707854069482969071624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673615379) (lf 3309933) (lf 1071977664975962182) (lf 32437673615379)) (node (lf 3825639465) (lf 109963646206010) (lf 3825639465) (lf 3825639465)) (node (lf 15101239449) (lf 130853897338990) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 9395896390) (lf 1040503) (lf 1040503))) (node (node (lf 999903581619609754) (lf 109964250251288) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021021) (lf 6641602571436743295004) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 135801497845808) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527037) (lf 129749620408334) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 882793493264105504) (lf 4764917767)) (node (lf 15704998060) (lf 1035935128759353396) (lf 15704998060) (lf 15704998060)) (node (lf 1459221260487139394) (lf 1144046258291195948) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 7231817306008113594376) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147990681) (lf 3342663) (lf 9445615774628938547260) (lf 12147990681)) (node (lf 132503030800529) (lf 1144039662764933220) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698586323) (lf 1144052859924365436) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 122055186694158) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129505521691) (lf 3473785) (lf 1153052355081388112) (lf 51129505521691)) (node (lf 12416524441) (lf 138551888052348) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 16576462862) (lf 6241869907) (lf 6241869907)) (node (lf 8523849851) (lf 1071978766501003358) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 109964250284060) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 9297996768450533867548) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329693) (lf 1153024867290767420) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 1153051255569743886) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 110512261111943) (lf 3326241) (lf 1153009474127659040) (lf 110512261111943)) (node (lf 12685025453) (lf 954870336271843392) (lf 12685025453) (lf 12685025453)) (node (lf 13490487432) (lf 9298023806540972556346) (lf 13490487432) (lf 13490487432)) (node (lf 68726792478821) (lf 6936768480020026228744) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429659287) (lf 3359063) (lf 8707863105269526151228) (lf 14429659287)) (node (lf 1387141674337476658) (lf 131951865495580) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14832804051) (lf 9396215822) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 846764700271607840) (lf 2007251) (lf 2007251))) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 136355549151352) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 84667093377050) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 87965628104718) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677861009) (lf 1008913529518686238) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325103) (lf 1080987066340999196) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 135804450734150) (lf 15101321377) (lf 15101321377)) (node (lf 70927023808577) (lf 7231970438291049119770) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 94568470151309) (lf 3359031) (lf 8781496952580097933360) (lf 94568470151309)) (node (lf 11142328850567662002214) (lf 136352865214584) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925315) (lf 9372062987713613070400) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 8191237149027105013768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893321) (lf 3318163) (lf 1153029265336959044) (lf 10268893321)) (node (lf 1564857) (lf 1116985076229275688) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 12013633606) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 1153018271026380848) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 117660831580246) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 6346391615862070296604) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 135800424103968) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 103359462211598) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15302295720) (lf 1116999921246863400) (lf 15302295720) (lf 15302295720)) (node (lf 96718788228421268288241712) (lf 1035937876062027806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162520133) (lf 999920075568562268) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358904001) (lf 1062934181703106586) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8191147090228696973344) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1008913530592428078) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933595480224) (lf 9297996777246626889772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135255904018658) (lf 792708304429236232) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1204243) (lf 3522881) (lf 8191345257408394657840) (lf 1204243)) (node (lf 97318524493969) (lf 1026943873429831776) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449731087) (lf 1117024664016584800) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735727) (lf 8781650052977196253192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 3309935) (lf 1153043558988234822) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 109964048859200) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 140754065391744) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 130851279847494) (lf 2089207) (lf 2089207))) (node (node (lf 18144022470681) (lf 1026927927625547800) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557073053) (lf 1080958479038251036) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862871) (lf 1062947930162167856) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 122052099571726) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 91269532549255) (lf 3490073) (lf 8781532972581023940640) (lf 91269532549255)) (node (lf 164933992316973) (lf 1144021519816441908) (lf 164933992316973) (lf 164933992316973)) (node (lf 125907840344261) (lf 9150422825756193669166) (lf 125907840344261) (lf 125907840344261)) (node (lf 8255299691) (lf 8191047997842755108872) (lf 8255299691) (lf 8255299691))) (node (node (lf 98966516727954) (lf 3260747) (lf 1062952873400778812) (lf 98966516727954)) (node (lf 8855234388183685070992) (lf 1144040762276560998) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 806229004821676040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 720660612170121242) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1279072875734892573) (lf 3195259) (lf 8781713150650979549278) (lf 1279072875734892573)) (node (lf 11584834534455804051482) (lf 131955623592020) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376087579) (lf 120958292295694) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 1153052355886841966) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954589) (lf 1026927927893983260) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 1035937875927810076) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 135802839941188) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 720660607472500762) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110512261243017) (lf 3440943) (lf 9445723845626832846880) (lf 110512261243017)) (node (lf 130304812916909) (lf 1035935129564659776) (lf 130304812916909) (lf 130304812916909)) (node (lf 647179) (lf 131954818678848) (lf 647179) (lf 647179)) (node (lf 1639378441399517284) (lf 8117360100739585015816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429708439) (lf 3490135) (lf 9445795918614033694780) (lf 14429708439)) (node (lf 12685090997) (lf 810734804009386014) (lf 12685090997) (lf 12685090997)) (node (lf 1810645) (lf 98417029251104) (lf 1810645) (lf 1810645)) (node (lf 2056419) (lf 990879888347725856) (lf 2056419) (lf 2056419))) (node (node (lf 121508719763613) (lf 107212585435160) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 1144050654458658936) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 135800021450778) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 1062937480237678606) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7084274890716363292816) (lf 1116999920575774750) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 9150611967044938924060) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 135805658841158) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889394241) (lf 8707709964190497603610) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 112161730035853) (lf 3522871) (lf 8117450194722365145136) (lf 112161730035853)) (node (lf 131403519221927) (lf 139651400097918) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 1117015866312949856) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 74772159971336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805780617) (lf 3440993) (lf 9445723865418042146884) (lf 10805780617)) (node (lf 1564851) (lf 837764098355052588) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 12013633616) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 990895281510514748) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915343) (lf 16107307019) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919687724) (lf 1080950782456741916) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9298167940976811344028) (lf 1112518861070893088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 1071960072789655566) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3154452519) (lf 878304193461829676) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 1080987066475216926) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13134604257418382426180) (lf 1153051258992459884) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304224686305) (lf 999883785980477466) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 13020315782) (lf 3211529) (lf 7231970441589584003104) (lf 13020315782)) (node (lf 11879653513) (lf 1144021519413788718) (lf 11879653513) (lf 11879653513)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 74772159512584) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269907) (lf 3227973) (lf 9445732861622180626480) (lf 1269907)) (node (lf 132503030849681) (lf 131956429316192) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580942) (lf 9372081019704308629600) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 84671790792718) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 120409073901723) (lf 3424627) (lf 1062970465587003472) (lf 120409073901723)) (node (lf 8120639513) (lf 1116998270368809024) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 135800423710734) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8658034805) (lf 129751768203344) (lf 8658034805) (lf 8658034805))) (node (node (lf 53328528793625) (lf 1135014318682636312) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 6862999529118679597084) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194702) (lf 103359462211635) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 999920069864292366) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1188972292462395396) (lf 3277083) (lf 999887084515278880) (lf 1188972292462395396)) (node (lf 11879686285) (lf 1008913531397734458) (lf 11879686285) (lf 11879686285)) (node (lf 1026937276696404162) (lf 9297996781644673400884) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846266603) (lf 6936696422425988169736) (lf 16846266603) (lf 16846266603))) (node (node (lf 116560313417880) (lf 3211601) (lf 999902477678149692) (lf 116560313417880)) (node (lf 434227) (lf 1135043458626453624) (lf 434227) (lf 434227)) (node (lf 12544308438262509879364) (lf 74774777217032) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 84671791153178) (lf 958547) (lf 958547))) (node (node (lf 121506840682651) (lf 3416479) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 1035951069262037088) (lf 12819341499) (lf 12819341499)) (node (lf 14967087323) (lf 129754385448974) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 84667093172238) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910161) (lf 1135014318951071772) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 1144024266984898588) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 990899682174271556) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099733975230) (lf 6936768489915630878746) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812294652502150) (lf 3309873) (lf 8781713116566119088160) (lf 900812294652502150)) (node (lf 15906218125) (lf 1135014321366990912) (lf 15906218125) (lf 15906218125)) (node (lf 1695949) (lf 9150593972437638709312) (lf 1695949) (lf 1695949)) (node (lf 139104396091627) (lf 8117414143935113560072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18143619768329) (lf 3195229) (lf 999906875724578884) (lf 18143619768329)) (node (lf 16443220149) (lf 963857191340261406) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 98418102992944) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 1153009474933358624) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730829) (lf 107213927612460) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 9150395792063801491480) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 1112518860668239898) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492541) (lf 882802288551657486) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624741008) (lf 878307491728326696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356162593) (lf 1135039057962696732) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 122057803939920) (lf 7181475939) (lf 7181475939)) (node (lf 14167680481138641207360) (lf 882790194729222170) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 9961593105863866925062) (lf 3473723) (lf 9445615768031868780592) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 1035944475614822484) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480269) (lf 1144039663100477540) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 1071931485487415304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253513) (lf 3539301) (lf 9445795923012080205892) (lf 1253513)) (node (lf 1564823) (lf 1135001673762045996) (lf 1564823) (lf 1564823)) (node (lf 15101255881) (lf 135804451127388) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 1153024868096147516) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 138551552508028) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899516968988) (lf 6641584557038233780252) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1826911) (lf 1112492473865175088) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 990899676335603726) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503532199) (lf 963877534184423468) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 131954818482216) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079493) (lf 792710509358350344) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956250817) (lf 8191345245313766752282) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 90117) (lf 9482770506747171569856) (lf 8781713113267584204826) (lf 90117)) (node (lf 1384489) (lf 131954482970668) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 1117024660258488360) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 990868892963012616) (lf 1892455) (lf 1892455))) (node (node (lf 97317584773261) (lf 3277117) (lf 1071953475719970864) (lf 97317584773261)) (node (lf 35737416605737) (lf 1008923977362178134) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 139654084493438) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1071931485487497224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416393353) (lf 3195245) (lf 140746078945350) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 131953476108340) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 129751768293484) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 1062957273595084868) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771900802187414) (lf 878297595049787416) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665309) (lf 1080956280014962716) (lf 103916399665309) (lf 103916399665309)) (node (lf 52232909938719) (lf 98418102419504) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224653501) (lf 5369282574) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 8781496943784004911136) (lf 1543626759)) (node (lf 12483674284) (lf 963877534721294388) (lf 12483674284) (lf 12483674284)) (node (lf 1728707) (lf 1080987067414741036) (lf 1728707) (lf 1728707)) (node (lf 197918938923048) (lf 1152996279987585032) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 12147957907) (lf 3211591) (lf 8191237177614407335996) (lf 12147957907)) (node (lf 132503030833297) (lf 131956697751652) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1135039062928752742) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 9395814414) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983952621714) (lf 3408249) (lf 1153043558988234832) (lf 981886983952621714)) (node (lf 12953526441) (lf 126457260146790) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 107760126033934) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018041) (lf 1071977666989375580) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 878300893853155356) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 900822190524940316) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 1112519962461585468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 1071978764487606286) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110510650499207) (lf 3178785) (lf 999887084515360800) (lf 110510650499207)) (node (lf 12684992653) (lf 1135014320964337722) (lf 12684992653) (lf 12684992653)) (node (lf 12027736550504384708614) (lf 9298167918430513791028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925347) (lf 8707583853505326350344) (lf 1925347) (lf 1925347))) (node (node (lf 10268893331) (lf 3375445) (lf 8707854098070271393852) (lf 10268893331)) (node (lf 1532083) (lf 756690508969213980) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 1071931486091722760) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 1071941383105658906) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 3408255) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 131956697333860) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 846775146571595802) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 792721498568917006) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893777) (lf 878307491057238046) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 9150548916650155622428) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 1112519962998456388) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 8191147086930162090010) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 112710479126669) (lf 3473717) (lf 8117414165925346115632) (lf 112710479126669)) (node (lf 61026184060943) (lf 125357748936804) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 1135039060378615872) (lf 1794255) (lf 1794255)) (node (lf 139104396091597) (lf 882780298453483528) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330428900450345598984) (lf 3162463) (lf 999906875724660804) (lf 10330428900450345598984)) (node (lf 516119) (lf 1134993977180651550) (lf 516119) (lf 516119)) (node (lf 52232641470535) (lf 107764153155652) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131093) (lf 999895883695505456) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636831121435) (lf 107215269789760) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738221912093) (lf 1135039057694261272) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441811996) (lf 87965628260384) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419804) (lf 1153018270220419086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15369412781) (lf 1026927928699289640) (lf 15369412781) (lf 15369412781)) (node (lf 70922862567457) (lf 1080958479172468766) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 135805658841168) (lf 1876069) (lf 1876069)) (node (lf 141304358969585) (lf 9445615755937240875034) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 792721500045443104) (lf 155655)) (node (lf 3288670217) (lf 878307492130979886) (lf 3288670217) (lf 3288670217)) (node (lf 7121298999747529801888) (lf 9297969755648862617644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927719) (lf 1152998479548645384) (lf 7449927719) (lf 7449927719))) (node (node (lf 96767761850508) (lf 3375425) (lf 1062946276331094064) (lf 96767761850508)) (node (lf 1369129474381414440) (lf 1117010368419266646) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5302181903) (lf 1080987070099095636) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735783) (lf 8781641045777941495816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85231410240267290920763402) (lf 3342701) (lf 1153042459476590662) (lf 85231410240267290920763402)) (node (lf 3825639449) (lf 1026922979286351930) (lf 3825639449) (lf 3825639449)) (node (lf 16711852233) (lf 135805659086958) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 120955675050054) (lf 974951) (lf 974951))) (node (node (lf 999903581619609750) (lf 954870333587488792) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557138605) (lf 6862963500321660567580) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 990890336124108848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664395965) (lf 130849266253838) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 8117450185926272122912) (lf 4765048839)) (node (lf 15704998062) (lf 131954483036212) (lf 15704998062) (lf 15704998062)) (node (lf 1459212463387459588) (lf 9298276000423524368428) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742819) (lf 693629114103578632) (lf 7315742819) (lf 7315742819))) (node (node (lf 14295474329) (lf 3162443) (lf 103359462293564) (lf 14295474329)) (node (lf 132504104607889) (lf 131956831969382) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 98415687041032) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 129751768203278) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51131384569883) (lf 3506553) (lf 8781650099156684619868) (lf 51131384569883)) (node (lf 16711622825) (lf 139651399680126) (lf 16711622825) (lf 16711622825)) (node (lf 8255152219) (lf 12013142030) (lf 8255152219) (lf 8255152219)) (node (lf 8389615723) (lf 1153043559793819742) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756967207516209176) (lf 954870333855924252) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 8265006121918684200988) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 1153057306910392380) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 6493974574551758274586) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 92919001391241) (lf 3457321) (lf 8191345248612301635616) (lf 92919001391241)) (node (lf 11879686285) (lf 963877535526600768) (lf 11879686285) (lf 11879686285)) (node (lf 647235) (lf 1144024268998164538) (lf 647235) (lf 647235)) (node (lf 59930565189677) (lf 7231916385199915925512) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546515) (lf 3408215) (lf 8781650081564498575420) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 1116978479159509020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 16577036302) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 882793497290637344) (lf 2007219) (lf 2007219))) (node (node (lf 14832378013) (lf 3211649) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026797) (lf 138554572406908) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 98416626024474) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 87966299193358) (lf 2072701) (lf 2072701))) (node (node (lf 123705863905425) (lf 1026927928028200990) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 9150593952646429409308) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 122052099489843) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023611969) (lf 846761397039104026) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 112160656195725) (lf 3408183) (lf 9445579739234849751088) (lf 112160656195725)) (node (lf 11879702695) (lf 138551888470140) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 1144030867007455316) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253527) (lf 3342687) (lf 8191345268403510935620) (lf 1253527)) (node (lf 1515687) (lf 1134999474738790440) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 9396215878) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 882808890453426236) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 123158389719136) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 7895918118056491204636) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 990890335050367008) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852565098911132447113276) (lf 990895278289027086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15302295724) (lf 1135014319756378152) (lf 15302295724) (lf 15302295724)) (node (lf 96718788228421268288241696) (lf 131954818400286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1112511168515915868) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751857) (lf 1071941381092065306) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707655924293503942688) (lf 1204359)) (node (lf 11342766217) (lf 1035935128356700206) (lf 11342766217) (lf 11342766217)) (node (lf 9445602264933327044768) (lf 8265006130714777223212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846502) (lf 846751500762988552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812127763) (lf 3547567) (lf 8781641067768174051376) (lf 1812127763)) (node (lf 132503030849705) (lf 1035951072684589152) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040845519) (lf 1144046261780856928) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 9445732839631948070920) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85232590957989897410068490) (lf 3482023) (lf 1071986461069115462) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 1008911879311720512) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 84665818103822) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 140746884644934) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 1035935126880305176) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472877) (lf 9297933718055750565916) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025162911) (lf 882808893070671932) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345000124) (lf 129749620490254) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3522841) (lf 9445615759235775758368) (lf 1122313)) (node (lf 1351139265865973805) (lf 878307492936286266) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 125908377215173) (lf 1144024268192858158) (lf 125908377215173) (lf 125908377215173)) (node (lf 13355992209000642732130) (lf 8707556831907562078216) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 116558702772370) (lf 3293515) (lf 1071960072789737532) (lf 116558702772370)) (node (lf 8855301943827497320592) (lf 136355549569144) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 806232303356608520) (lf 1744981) (lf 1744981)) (node (lf 140753663541424) (lf 792718206208180250) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751533025091634) (lf 1135023663994601556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6107586587) (lf 135804450734094) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 720660604922314766) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357598865) (lf 1035935127148740636) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523358271) (lf 131954818383900) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 107764152664132) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 720660608143589402) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 756688309946753158) (lf 3457327) (lf 8707863089876363362336) (lf 756688309946753158)) (node (lf 130304007577741) (lf 131954280783936) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 1117002671636545600) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 9445525674049088651272) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429642887) (lf 3539287) (lf 9445804925813288452156) (lf 14429642887)) (node (lf 12685090997) (lf 837756401773658142) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 87970326437920) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 999887087602483232) (lf 2056403) (lf 2056403))) (node (node (lf 12684861581) (lf 107212853870620) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504349) (lf 1144052853481914492) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 990890334647713818) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019261) (lf 1071944679626637326) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8264866511433774596240) (lf 1135014319085289502) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 9298185919634883772444) (lf 17114325151) (lf 17114325151)) (node (lf 17248821409) (lf 140754065293382) (lf 17248821409) (lf 17248821409)) (node (lf 70926620958785) (lf 8781496940485470027802) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 43433863667727) (lf 3359035) (lf 8191237171017337569328) (lf 43433863667727)) (node (lf 131404458762415) (lf 963886881576763476) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 1135030264822464608) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 990866690986786824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416458905) (lf 3490145) (lf 8707863109667572662340) (lf 12416458905)) (node (lf 1466535) (lf 864785696119324716) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 9396215888) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 999902480765272124) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550798358) (lf 16107307075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687708) (lf 9150296715071022415900) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298167940976811278492) (lf 1071944679626792992) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 1153024867290284046) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912548903) (lf 878307491996762156) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 1080990365010149406) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681093) (lf 76974940864520) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224686273) (lf 1062934181703188506) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 4630585349) (lf 3227913) (lf 846764695573987360) (lf 4630585349)) (node (lf 12416524425) (lf 878304193998700596) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 8121016421) (lf 990866690986328072) (lf 8121016421) (lf 8121016421))) (node (node (lf 1728659) (lf 3260741) (lf 9445795912016963928112) (lf 1728659)) (node (lf 106114751766697) (lf 1117015865977405536) (lf 106114751766697) (lf 106114751766697)) (node (lf 22549241934) (lf 1080990369707769956) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017710) (lf 87970325725198) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 837756402579759250) (lf 3506547) (lf 1071977664975962192) (lf 837756402579759250)) (node (lf 12953526453) (lf 1135012668878323776) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 98418102239246) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658034745) (lf 130851279847504) (lf 8658034745) (lf 8658034745))) (node (node (lf 53330676293663) (lf 1144021517937393688) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971869) (lf 7084360458003596869660) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265145767599913156766) (lf 103366106153020) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 1062970465587003406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188972293469052934) (lf 3326235) (lf 1062937480237989920) (lf 1188972293469052934)) (node (lf 15906250925) (lf 1026927929907249210) (lf 15906250925) (lf 15906250925)) (node (lf 1026937276964839618) (lf 8265006135112823734324) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941739) (lf 720650711867850760) (lf 1941739) (lf 1941739))) (node (node (lf 1237015) (lf 3244369) (lf 1062952873400860732) (lf 1237015)) (node (lf 483379) (lf 1144050657881211000) (lf 483379) (lf 483379)) (node (lf 1531287651155091538) (lf 98415418146824) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958515) (lf 84671791235098) (lf 958515) (lf 958515))) (node (node (lf 10537361549) (lf 3441021) (lf 10537361549) (lf 10537361549)) (node (lf 12685107355) (lf 131956428898400) (lf 12685107355) (lf 12685107355)) (node (lf 14832853203) (lf 129750358917134) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 84667764260878) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954577) (lf 1144021518205829148) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228243487) (lf 8412670146501176623132) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695200) (lf 1112511166905303108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881518900173848766) (lf 7231916395095520575514) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 900812294652559497) (lf 3326257) (lf 9445804910420125663264) (lf 900812294652559497)) (node (lf 130304812884109) (lf 1144021520621748288) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679555) (lf 9298167925027583557696) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 8191201120230085984264) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 31338296188937) (lf 3244381) (lf 1062957271447289924) (lf 31338296188937)) (node (lf 16443220149) (lf 1008893187614048286) (lf 16443220149) (lf 16443220149)) (node (lf 14832804037) (lf 96766419460144) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 846773496364630064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8117414157133615939724) (lf 95667175841838) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 131954818351128) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861204) (lf 806241101060374560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889361469) (lf 96761721257998) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8265006124671490523280) (lf 109964250382376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222010417) (lf 9298275991627431346204) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181492323) (lf 135804584968272) (lf 7181492323) (lf 7181492323)) (node (lf 141304359002361) (lf 8117450182627737239578) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9961593105864873598986) (lf 3506491) (lf 96762392526896) (lf 9961593105864873598986)) (node (lf 1450033) (lf 131955624009812) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 131956832010342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1152996279988043784) (lf 1957999) (lf 1957999))) (node (node (lf 1515673) (lf 3211625) (lf 120952453726278) (lf 1515673)) (node (lf 2023615) (lf 109962840899630) (lf 2023615) (lf 2023615)) (node (lf 16711950551) (lf 122057804316766) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 107761535336516) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 139651064135806) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 900812294920142876) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 882802288551682096) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 999906875724562446) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419399) (lf 1008913530458210348) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744801) (lf 1144024267790204968) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443613413) (lf 846753704886894600) (lf 16443613413) (lf 16443613413)) (node (lf 141303956119745) (lf 8707854079378573721626) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155653) (lf 9482770506746634698944) (lf 9445795899922336022554) (lf 155653)) (node (lf 3288670247) (lf 1116999921515298860) (lf 3288670247) (lf 3288670247)) (node (lf 141300197695665) (lf 6862999537914772619308) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927779) (lf 999876092217769992) (lf 7449927779) (lf 7449927779))) (node (node (lf 97317584773257) (lf 3309885) (lf 1153018270220599344) (lf 97317584773257)) (node (lf 1369121227842879528) (lf 1026938375871692886) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5436465167) (lf 1144050658216755320) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538449985582) (lf 1152996279988125704) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269787) (lf 3244397) (lf 999920069864292422) (lf 1269787)) (node (lf 1515577) (lf 1135006071808557108) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 135805524869228) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 1071964472849842244) (lf 16443416757) (lf 16443416757))) (node (node (lf 999887088878043286) (lf 878300893584719896) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139100906021045) (lf 9150341751067296202780) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 96765009772592) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 120952453644302) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617368583) (lf 3260687) (lf 9445579730438756728864) (lf 2617368583)) (node (lf 15704899756) (lf 1008913530995081268) (lf 15704899756) (lf 15704899756)) (node (lf 1859779) (lf 1080989266438029356) (lf 1859779) (lf 1859779)) (node (lf 197920146882600) (lf 6493947543058389352456) (lf 197920146882600) (lf 197920146882600))) (node (node (lf 12147990675) (lf 3227975) (lf 8707746011679214305340) (lf 12147990675)) (node (lf 106114751733905) (lf 1117018065000661092) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107619411) (lf 1135043461646352504) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363565) (lf 9395896334) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 3424633) (lf 1071986461069115472) (lf 1286173)) (node (lf 12953526425) (lf 16107765904) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 135802839924750) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 1153042460282191964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756950164884652056) (lf 878304192388087836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 8264979100320919928860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 1153024867290284083) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 1153043558988234766) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001325703) (lf 3211553) (lf 1062937480238071840) (lf 92919001325703)) (node (lf 15906349229) (lf 1144021520219095098) (lf 15906349229) (lf 15906349229)) (node (lf 98531217821735768159698950) (lf 1135039059573309492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056427) (lf 8781370829800298774536) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 3391829) (lf 8781641074365243818044) (lf 10671562903)) (node (lf 1466515) (lf 864776900026302492) (lf 1466515) (lf 1466515)) (node (lf 1745107) (lf 9395658766) (lf 1745107) (lf 1745107)) (node (lf 2056437) (lf 1153006176398475290) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 3441023) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1135032460087623780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 1112492472388780058) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 846764694902669326) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863938193) (lf 109964250300446) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 12013142086) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 8781442897289941483546) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 112711552868493) (lf 3506485) (lf 8191201142220318539824) (lf 112711552868493)) (node (lf 61026049777679) (lf 126457260564582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925327) (lf 1144046259633373248) (lf 1925327) (lf 1925327)) (node (lf 139104396091565) (lf 882780299124572168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261038684137005064) (lf 3211615) (lf 1062957271447371844) (lf 1261038684137005064)) (node (lf 93696104730989123072213014) (lf 109962438246440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 135802840514628) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 1062946278478807088) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165851) (lf 13423370384) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 1144046256949018648) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 135800424022048) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419772) (lf 882808885621522446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12081004712) (lf 1035935127954047016) (lf 12081004712) (lf 12081004712)) (node (lf 70922862469153) (lf 9297933719155262193694) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693667) (lf 140749501890640) (lf 7315693667) (lf 7315693667)) (node (lf 141304358969537) (lf 84667764621338) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 792721500716531744) (lf 548871)) (node (lf 3825541129) (lf 109964250431534) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933595545776) (lf 7084387488397454164012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 693629111150690312) (lf 6912794663) (lf 6912794663))) (node (node (lf 96767761850504) (lf 3408193) (lf 1071953475720052784) (lf 96767761850504)) (node (lf 106114751783085) (lf 1135024766928781398) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 1080987070233313366) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 9445723832432693313544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590831888008332066826) (lf 3162479) (lf 1062971565098647622) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 131953878761530) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 140746884644915) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 122055186694214) (lf 974935) (lf 974935))) (node (node (lf 999903581552459926) (lf 963877532842246168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138589) (lf 7084324429206577840156) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664121374) (lf 999895880608145456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104127525053) (lf 140746078863374) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 8191237162221244547104) (lf 10134560903)) (node (lf 1417261) (lf 1116999922052169780) (lf 1417261) (lf 1417261)) (node (lf 1459221259480481796) (lf 9372062976718496792620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 693629114774667272) (lf 8255283307) (lf 8255283307))) (node (node (lf 14295670937) (lf 3195211) (lf 990895278289109052) (lf 14295670937)) (node (lf 7084346957107568115856) (lf 1117019164512288870) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698602707) (lf 98415417606152) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541484) (lf 130851279847438) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51131384602653) (lf 3539321) (lf 9445732885811436437596) (lf 51131384602653)) (node (lf 16711622809) (lf 1008922874427998292) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 16576544782) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 1071986463082397804) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521357631633) (lf 963877533110681628) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592315) (lf 9298023790048298139676) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 107756837699635) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 6936696432321592819738) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110511187435657) (lf 3440941) (lf 8707854082677108604960) (lf 110511187435657)) (node (lf 15906250925) (lf 1008913531800387648) (lf 15906250925) (lf 15906250925)) (node (lf 745551) (lf 1080987068354265146) (lf 745551) (lf 745551)) (node (lf 68726792478765) (lf 792708305905909768) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429642899) (lf 3424599) (lf 9445732868219250393148) (lf 14429642899)) (node (lf 1387172460663054386) (lf 1134992877669023772) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832804037) (lf 98416626597914) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 87970326036512) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 3309953) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 139654084034686) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 135800021368858) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889607277) (lf 990879885126008846) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454617) (lf 1035935127282958366) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 9371954881531346681884) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 135804584968262) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 846761397710192666) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 112161729937549) (lf 3424567) (lf 882802288686039088) (lf 112161729937549)) (node (lf 12819243183) (lf 139651399532555) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 1144031966519083094) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 130307497500845) (lf 8781532959386884407304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929289) (lf 3375457) (lf 8707854102468317904964) (lf 88520954929289)) (node (lf 1515671) (lf 1144006673993547816) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 16577036358) (lf 14967038103) (lf 14967038103)) (node (lf 7852564565) (lf 103363488825404) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 125357412974692) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 8264852999531353325596) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 1112511164489383968) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 999902477677985806) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125356406571176) (lf 1144021519011135528) (lf 125356406571176) (lf 125356406571176)) (node (lf 96718788228421268288176160) (lf 1144024267119116318) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 1062970470351863900) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 1153006175592693786) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 8781442900588476366880) (lf 1597575)) (node (lf 97318121824393) (lf 1116999921649516590) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 1080969475228434476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135255434215590) (lf 882780298318823432) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5570256915) (lf 3178821) (lf 9445723854422925869104) (lf 5570256915)) (node (lf 106114751783057) (lf 131956428505099) (lf 106114751783057) (lf 106114751783057)) (node (lf 15973728463) (lf 9298276029010826690656) (lf 15973728463) (lf 15973728463)) (node (lf 140203773452463) (lf 8781713103371979554824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 3359091) (lf 1153051255569743942) (lf 102815008792731)) (node (lf 3825541145) (lf 1026926277821235264) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 98416625664014) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 120955675050064) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793629) (lf 131954482806808) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472861) (lf 900815593455075356) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 1112496872717058108) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513899808129212) (lf 130849266335758) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9740061028098481635332) (lf 3162395) (lf 87966299504672) (lf 9740061028098481635332)) (node (lf 1450157) (lf 109964250529850) (lf 1450157) (lf 1450157)) (node (lf 954875284611965122) (lf 7084387492795500675124) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040960235) (lf 8781343808202534502408) (lf 16040960235) (lf 16040960235))) (node (node (lf 116560313385106) (lf 3342667) (lf 1153024867290366012) (lf 116560313385106)) (node (lf 8855301943827497287824) (lf 138554572824700) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 51132995625029) (lf 806241099449761800) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663525040) (lf 846761401736724506) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 88521223397517) (lf 3375485) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 131955757809750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255135771) (lf 122057803939854) (lf 8255135771) (lf 8255135771)) (node (lf 8255266875) (lf 846761396367736846) (lf 8255266875) (lf 8255266875))) (node (node (lf 106113677910169) (lf 131954482839580) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 1117002669220626460) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 135802840023108) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106334) (lf 8707583863400931000346) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 900803498022609030) (lf 3178801) (lf 8781650066171335786528) (lf 900803498022609030)) (node (lf 12684992653) (lf 131954483134528) (lf 12684992653) (lf 12684992653)) (node (lf 745483) (lf 1144024269400817728) (lf 745483) (lf 745483)) (node (lf 1639378441399517228) (lf 846751501434454024) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7895918115861830975622) (lf 3490139) (lf 107757508804676) (lf 7895918115861830975622)) (node (lf 1515701) (lf 109961767157790) (lf 1515701) (lf 1515701)) (node (lf 1745093) (lf 135800424595488) (lf 1745093) (lf 1745093)) (node (lf 2056371) (lf 1062937482385784864) (lf 2056371) (lf 2056371))) (node (node (lf 14832345229) (lf 107212988088350) (lf 14832345229) (lf 14832345229)) (node (lf 68723570860085) (lf 9297861658262689251352) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 1112510064575086618) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 1153009474127265806) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 1080990364875931676) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 120958292295760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14167680482238421467232) (lf 9445579727140221845530) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9961448981879698046982) (lf 3391803) (lf 8707746005082144538672) (lf 9961448981879698046982)) (node (lf 16040452263) (lf 1008922877850550356) (lf 16040452263) (lf 16040452263)) (node (lf 15906611405) (lf 1144037464077221984) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 999873890375745544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1319065) (lf 3514795) (lf 8781650085962545086532) (lf 1319065)) (node (lf 1466519) (lf 109962706681900) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 16577036368) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 1062952875548573756) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 16107724944) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 9297870667660967264284) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 1112519960582537248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 107756837699598) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 109964250415148) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 9150620975343705309214) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676963) (lf 693631317556019208) (lf 15906676963) (lf 15906676963)) (node (lf 141304224555201) (lf 1071941381092147226) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1105927) (lf 3326217) (lf 846764696245076000) (lf 1105927)) (node (lf 101716705222793) (lf 878307492533633076) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 131954818514988) (lf 680003) (lf 680003)) (node (lf 6913040425) (lf 999873890375286792) (lf 6913040425) (lf 6913040425))) (node (node (lf 10403111059) (lf 3293509) (lf 882808885755805756) (lf 10403111059)) (node (lf 132503030833321) (lf 1135030264486920288) (lf 132503030833321) (lf 132503030833321)) (node (lf 184724396580942) (lf 1117024664285020260) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 96766418878478) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981871590655615122) (lf 3539315) (lf 1153042459476590672) (lf 981871590655615122)) (node (lf 12416622761) (lf 1144019868133081152) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 135802302988302) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515448) (lf 140746884644944) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342732825) (lf 878288799225069596) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905906333) (lf 8264952078723155656732) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194654) (lf 103362079621180) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 1071977664975962126) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1188972293469052932) (lf 3391773) (lf 1071944679626948640) (lf 1188972293469052932)) (node (lf 1548461) (lf 1035935129162006586) (lf 1548461) (lf 1548461)) (node (lf 12027736550504854511682) (lf 9298023803242437673012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 720650712538939400) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080579607) (lf 3260753) (lf 1071960072789819452) (lf 2080579607)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 1531287650685304900) (lf 135798813491208) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007699) (lf 990876589812842522) (lf 1007699) (lf 1007699))) (node (node (lf 12684861595) (lf 3539325) (lf 12684861595) (lf 12684861595)) (node (lf 16845873339) (lf 1117015862554853472) (lf 16845873339) (lf 16845873339)) (node (lf 16846135515) (lf 130853897093134) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 990876586591076366) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 878294296917508126) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341871) (lf 9150539909450900865052) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450596896) (lf 1062957276212330564) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9408965512754617893054) (lf 792718201510559770) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122891) (lf 3375413) (lf 7231970450385677025328) (lf 122891)) (node (lf 1433647) (lf 116561655914580) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 9371954901322555981888) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 8707709954294892953608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261025489527685128) (lf 3277149) (lf 1071964470836248644) (lf 1261025489527685128)) (node (lf 2007221) (lf 1026907586123563038) (lf 2007221) (lf 2007221)) (node (lf 16443482325) (lf 103363488743475) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 882802293383659568) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 107214061830190) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 1144024266716463128) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839366271999406669852) (lf 846775146974248992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 96762392346638) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12148121769) (lf 954870334661230632) (lf 12148121769) (lf 12148121769)) (node (lf 35738222010401) (lf 8486258965512056012830) (lf 35738222010401) (lf 35738222010401)) (node (lf 15504023779) (lf 129754385449040) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002353) (lf 8191237158922709663770) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 81605370723245044522893318) (lf 3522875) (lf 990888681219342384) (lf 81605370723245044522893318)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 1144040762612105318) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 990866690986868744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 101715631349897) (lf 3309929) (lf 122052099571782) (lf 101715631349897)) (node (lf 1368215) (lf 837768496401563700) (lf 1368215) (lf 1368215)) (node (lf 15101255833) (lf 135804585345118) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 107761535418436) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365609119) (lf 878287699444989976) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 7822176177757792567324) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690001951) (lf 882803945067020336) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 1062957271447273486) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503581351) (lf 1026927928967725100) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 1080987067146305576) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 882782501905924104) (lf 15906676933) (lf 15906676933)) (node (lf 141303419248833) (lf 8781641055673546145818) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 548869) (lf 9482770504547611443392) (lf 6936768493214165762080) (lf 548869)) (node (lf 2751782921) (lf 1135014320024813612) (lf 2751782921) (lf 2751782921)) (node (lf 141300197695649) (lf 7084360466799689891884) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024071) (lf 1062926487001071624) (lf 6913024071) (lf 6913024071))) (node (node (lf 87970662154376) (lf 3326269) (lf 990888681219424304) (lf 87970662154376)) (node (lf 1369129474381430828) (lf 1035945575126450262) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375989319) (lf 1144052857240010876) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 8191345235418162102280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 32437673631771) (lf 3260781) (lf 1062970465587003462) (lf 32437673631771)) (node (lf 4362543157) (lf 864793392700719162) (lf 4362543157) (lf 4362543157)) (node (lf 16711950549) (lf 130851279847475) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 1153029266142658628) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104918) (lf 878307490654584856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 9297915703657241051164) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825364418591) (lf 98418102501424) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 122052099489806) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 882793492593016864) (lf 4764852231)) (node (lf 128655344124076) (lf 1026927929504596020) (lf 128655344124076) (lf 128655344124076)) (node (lf 1613893) (lf 1135039059036438572) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6936669400828223897608) (lf 1925227) (lf 1925227))) (node (node (lf 14295670931) (lf 3293511) (lf 8781532987974186729532) (lf 14295670931)) (node (lf 132504104607913) (lf 1135032463510175844) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 1144050660901109880) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 120955675049998) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537319477275) (lf 3449251) (lf 1153051255569743952) (lf 33537319477275)) (node (lf 16711688377) (lf 136352864796792) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 12013060110) (lf 6376104027) (lf 6376104027)) (node (lf 2056315) (lf 1062971567246245982) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225564) (lf 878307490923020316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 1080966175619760156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051153) (lf 1153024870713393212) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985967) (lf 1071986461069115406) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110511187370119) (lf 3277089) (lf 1071944679627030560) (lf 110511187370119)) (node (lf 15906218125) (lf 109964250579008) (lf 15906218125) (lf 15906218125)) (node (lf 13490495625) (lf 8265006138411358617658) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 9445453616455050592264) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3490133) (lf 9445723861019995635772) (lf 10268893319)) (node (lf 1482805) (lf 1026906486611935260) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 12013633550) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 792721504743063584) (lf 2007267) (lf 2007267))) (node (node (lf 10805813389) (lf 3506559) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 131956831551590) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 882803943590625306) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 882793492458504206) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454621) (lf 963877533244899358) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341567) (lf 8412724189696705167388) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 16576544838) (lf 17248821471) (lf 17248821471)) (node (lf 70927023808609) (lf 9445525683944693301274) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 112711552966797) (lf 3522869) (lf 8707709976285125509168) (lf 112711552966797)) (node (lf 11142112670088899641358) (lf 16107765955) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794243) (lf 9298276011418640646208) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 8117450172732132589576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10805780631) (lf 3277151) (lf 1071964470836330564) (lf 10805780631)) (node (lf 1515699) (lf 131952670801960) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 9395814451) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566565) (lf 1071953477733564464) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 116561319952468) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 6198817663272125448220) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 98417028759584) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 103358791122958) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15302230184) (lf 131954482937896) (lf 15302230184) (lf 15302230184)) (node (lf 96716463925156082222497824) (lf 8486367051903113101342) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778806341) (lf 140754065293392) (lf 6778806341) (lf 6778806341)) (node (lf 141304358904033) (lf 999883785980395546) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 8117360113933724549152) (lf 548883)) (node (lf 10920724719606218145800) (lf 954870335063883822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445602264933595545760) (lf 8264979109117012951084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 720650709317566472) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 792721505079361672) (lf 3440961) (lf 1153018270220681264) (lf 792721505079361672)) (node (lf 106114751783081) (lf 1144031966183538774) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989263) (lf 9150621006130030886998) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735759) (lf 8707863076682223829000) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897477251082) (lf 3285391) (lf 1071978764487606342) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 1135009370343440442) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 140749501988992) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 129751768203334) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 1008913529116033048) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 900814493943431196) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862875) (lf 999897535378866224) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131228) (lf 120952453726222) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 8707745996286051516448) (lf 11208302727)) (node (lf 59927477755949) (lf 1135014320561684532) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910645915652) (lf 9372080991117006307372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960547) (lf 8117261021547782684680) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295670941) (lf 3244363) (lf 999902477678067772) (lf 14295670941)) (node (lf 8855301943827497320616) (lf 1135033563021803622) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 135798812950536) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 140746884644878) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10478164998020239958042) (lf 3187075) (lf 9445795936206219739228) (lf 10478164998020239958042)) (node (lf 1531963) (lf 1035944472192270420) (lf 1531963) (lf 1531963)) (node (lf 8255168603) (lf 120952453488654) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 1153051256375214188) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910173) (lf 1008913529384468508) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 1026930676673052700) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 107760126050372) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358756543) (lf 7231844337501482516506) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110512261177481) (lf 3408175) (lf 8781641058972081029152) (lf 110512261177481)) (node (lf 103915728511117) (lf 1026927930309902400) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 9298167921729048674362) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 792708306576998408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546503) (lf 3473751) (lf 8781713131959281877052) (lf 10671546503)) (node (lf 1387172460931489842) (lf 774706006990356510) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16443482325) (lf 87970325880864) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 87970326118432) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 13423370251) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 1135043455203901560) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 98416626106394) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607261) (lf 999887084514967566) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454609) (lf 131954482855966) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226783) (lf 1080989265364287516) (lf 12819226783) (lf 12819226783)) (node (lf 15101304993) (lf 135805524607046) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590849) (lf 8191201130125690634266) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 918828892453732493) (lf 3506487) (lf 882802289357127728) (lf 918828892453732493)) (node (lf 16040468655) (lf 139651399532611) (lf 16040468655) (lf 16040468655)) (node (lf 14832738501) (lf 131956429357152) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 9445615746041636225032) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893321) (lf 3408225) (lf 8781641078763290329156) (lf 10268893321)) (node (lf 2023609) (lf 810742500590780460) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951382) (lf 9395896371) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 103363488907324) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 126456924602470) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570745373) (lf 8412426952121298173980) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 1062947929088426016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 1062952873400696846) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368103) (lf 878300894926897196) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 8486457123895660675102) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 1071986465699643500) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751809) (lf 990876586591518746) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 9445525687243228184608) (lf 1597587)) (node (lf 12416589993) (lf 1135014320159031342) (lf 12416589993) (lf 12416589993)) (node (lf 1597507) (lf 9150449846254446313516) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 74771488423944) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1237139) (lf 3195205) (lf 8781650074967428808752) (lf 1237139)) (node (lf 132504104607919) (lf 131956428505155) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773255855) (lf 9445795890026731372552) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102815008776339) (lf 3391859) (lf 999920069864292432) (lf 102815008776339)) (node (lf 8120639529) (lf 131954281414720) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 98417028366350) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 122055186694224) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 1116999920173121560) (lf 35736342749209) (lf 35736342749209)) (node (lf 103915996946589) (lf 7895990175650529263644) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 103358791122995) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 140746078945294) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188963496369373188) (lf 3195163) (lf 990879885126320160) (lf 1188963496369373188)) (node (lf 12685025453) (lf 963877535123947578) (lf 12685025453) (lf 12685025453)) (node (lf 1026932878649893058) (lf 8264979113515059462196) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726115) (lf 9445426594857286320136) (lf 15906726115) (lf 15906726115))) (node (node (lf 116560313417874) (lf 3178833) (lf 990895278289190972) (lf 116560313417874)) (node (lf 8855301943827363070096) (lf 139654084452478) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 64327672045637) (lf 74771488727048) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 882790198755754010) (lf 1007733) (lf 1007733))) (node (node (lf 103914654638235) (lf 3391869) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751532957909018) (lf 1026943870007279712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 129749620252686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114248139091603012690067514) (lf 882790193923571726) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 123705863954585) (lf 1116999920441557020) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 1135017067730141212) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 990899676335603763) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106302) (lf 8781370839695903424538) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 900812294115631238) (lf 3211569) (lf 9445732852826087604256) (lf 900812294115631238)) (node (lf 15906349229) (lf 1116999922857476160) (lf 15906349229) (lf 15906349229)) (node (lf 12175328519692063621130) (lf 1080987068756918336) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399468076) (lf 846751502105542664) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1253401) (lf 3178845) (lf 990899676335620164) (lf 1253401)) (node (lf 1548469) (lf 954849992085504030) (lf 1548469) (lf 1548469)) (node (lf 2007253) (lf 96766418903088) (lf 2007253) (lf 2007253)) (node (lf 1859795) (lf 1071944681640542240) (lf 1859795) (lf 1859795))) (node (node (lf 14832607389) (lf 107213659177000) (lf 14832607389) (lf 14832607389)) (node (lf 33539064438813) (lf 1080958478769815576) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 1062947928685772826) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 846773490995822606) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8265006124671624773776) (lf 878296496611885096) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356260913) (lf 1117024659453181980) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040483) (lf 135804450734160) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421270592) (lf 882790194058133530) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9961593097067773902854) (lf 3440955) (lf 8781532981377116962864) (lf 9961593097067773902854)) (node (lf 16040583343) (lf 1026937276360065108) (lf 16040583343) (lf 16040583343)) (node (lf 14832738445) (lf 131956697792612) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 1062924286098456584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393353) (lf 3539297) (lf 8781713136357328388164) (lf 12416393353)) (node (lf 1564839) (lf 131952939237420) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 120958292688988) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 1071960074803331132) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 136352529252472) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714816837451367415836) (lf 9371657643955939688476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976408625308) (lf 846775148047990832) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 107757508788238) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 954870334929666092) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 9298194927933650157598) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789637) (lf 720652915320291336) (lf 15369789637) (lf 15369789637)) (node (lf 141303956250849) (lf 1153006175592775706) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1006706695) (lf 3162383) (lf 8191201133424225517600) (lf 1006706695)) (node (lf 828759099802173576) (lf 109964250480692) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 811075) (lf 1144024268058640428) (lf 811075) (lf 811075)) (node (lf 8121016361) (lf 1062924286097997832) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161207443) (lf 3342661) (lf 882808886426894396) (lf 14161207443)) (node (lf 106114751766673) (lf 1144037463741677664) (lf 106114751766673) (lf 106114751766673)) (node (lf 22549364817) (lf 1135039062794535012) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762365821102) (lf 103363488743438) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983952629915) (lf 3252619) (lf 1062971565098647632) (lf 981886983952629915)) (node (lf 12416622745) (lf 123158725263456) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 107756703342606) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018101) (lf 999920072951316572) (lf 17249018101) (lf 17249018101))) (node (node (lf 53328528777241) (lf 878294296783290396) (lf 53328528777241) (lf 53328528777241)) (node (lf 7084401006900703232156) (lf 9297969746852769595420) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161129118) (lf 135802303152188) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 69827243663455) (lf 1153042459476590606) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 84122371432583) (lf 3490077) (lf 1153009474127577120) (lf 84122371432583)) (node (lf 1417357) (lf 131954483085370) (lf 1417357) (lf 1417357)) (node (lf 12027664488512300269574) (lf 1144024268595511348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 8117288043145546956808) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838675991) (lf 3293521) (lf 1153024867290447932) (lf 5838675991)) (node (lf 417811) (lf 131951597060120) (lf 417811) (lf 417811)) (node (lf 1531287651155091524) (lf 990890333439754248) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 679987) (lf 999883789067599898) (lf 679987) (lf 679987))) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (node (lf 138001394393243) (lf 1135030261064368224) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 140749501890574) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 1062934181702746126) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677893785) (lf 878296495940796446) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341855) (lf 8265105201110486532124) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976316379168) (lf 1112518863486812228) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 2105473) (lf 792718202181648410) (lf 2105473) (lf 2105473)))) (node (node (node (lf 221195) (lf 3391797) (lf 846773491667009584) (lf 221195)) (node (lf 26941189316623) (lf 117661167542358) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925325) (lf 9150611986836148224064) (lf 1925325) (lf 1925325)) (node (lf 132507057823949) (lf 8781496930589865377800) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1261038684137005078) (lf 3293533) (lf 1153029265336877124) (lf 1261038684137005078)) (node (lf 516153) (lf 1035914785378320414) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 103366106644540) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 96766419058736) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454295) (lf 107214464483380) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977629) (lf 1080981568514342936) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861148) (lf 1112492472791433248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366077) (lf 990888681219162126) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369347241) (lf 963877533915988008) (lf 15369347241) (lf 15369347241)) (node (lf 35738221944865) (lf 8264916051025648255006) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772459235) (lf 135805524607056) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 8707745992987516633114) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 88520417976457) (lf 3178813) (lf 999895880608301104) (lf 88520417976457)) (node (lf 35737416622125) (lf 1135023667417153620) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 136355549610104) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 999873890375827464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780617) (lf 3441003) (lf 129749620490310) (lf 10805780617)) (node (lf 2023591) (lf 864790094165835828) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 129751768203315) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 990899679557025860) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 878288798956634136) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187741) (lf 7895963154052764991516) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825498701855) (lf 882802291974373424) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 1071964470836232206) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515783) (lf 1035935128222482476) (lf 15503515783) (lf 15503515783)) (node (lf 106115557105825) (lf 1080989266169593896) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547845) (lf 76974941323272) (lf 16443547845) (lf 16443547845)) (node (lf 9482770506747171700960) (lf 8707863086577828479002) (lf 9482770506747171700960) (lf 9482770506747171700960)))))))
set_option maxRecDepth 524288 in
private def p40294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x385c07880b2a50b051c29c847723064a0423681b91f1a0f844d35283889a158493ac4b30166035c01b41a9920e243c46e8883120624cc422848509023e1c0ae83df24ea3e1429c8ea3250604940938f3901324a040908f8d065e16e41b881a9058e035c0585283890a241c48788dd24ea3e1475184811f0e0f7c4818933108a05740d385b91f1a4a0629c847702aa170c3eb527f824a49f611f8070a4f7134405c4847921e211a93cc93311b123ee320869e8faf13442b74623890a120c92a848108fa113c22687d71f163e247c38f8d1ece49843d586551f0a240c48289071266247c487885711f6226446e92751e92172c2cf859d08ce117423585451e7204ac2b084b309da34a4693847d1d46188c70b807f01fe07641ea922d051600bc10180528c4745dc12e86a30c0645d41058f750c46178c21d5275889a49d293bc20b007149d62da9268a4e719042365271847e0792936c5c70b3d49ae29c859ea4c314e43d59260a4cf14e4930c5c30b3d49567c4822f1ecd491632082248faf113c93086550f7e1204241848504f611f49228f8b1f0e3d9c1f0926b1c2e1f5c7a4807f12963e143ca92669297171493647d7890a12047c38907121e23744818933129611f422685b90fae1e6c92a92691f09495629c9254a4d712142408f8709063e2c481893311721efc23e803324d617249368f8524df16cc24f526d88ee053c29c859f0ade15cc3d886fd0f2149ae3df8f49082202342dc8b1b162617043ca5269825a157a933c5c90b662cfa932c20b0515498e04c8798a4c312147c4525f8c8208aa92ec09924b7151408e52598516495e42c88bea4ab17042cf52538e2a1c442d1525188ba1164927c7150e221662926c15103b5492e20181d8a49312147b3524788fe49162428ea2a48702cc1c680b49073243c41c52418d521a7a91fc7ab0b3d1dce3b9877f0db548f61378224a47711fc91cc481090a3e1a91bc4d5016548d607a923389aa48c604c80b2a45f242446f522d87f6101c181522b858a0062914c8090d22200a913c47f090a3dd242cc8e910b1489623c8070a2db11d48b652238b6a127a484c8e91211168623980708b3b1684231859c8d1f1194235859a8d131a3c344846ca36f1c441e691b68f731c443dc5221888e10e290fc32b043d487640f892f102d486e17682e9031948662e28572916b22d422b5217912e22e28f0c3c70819206e48f881a927f478449f52159266240a909c5210a361f8c37b8724a4230f1c3f48412866b0aec0838334a41f0aec19a520d85da0ba40c14941928224fa392c70f06561c92905c53102e20432904c2f90825481e0e38410a40b070c20852039042225e4998896a403454c48051ffa31610b28fec2fd030547ee452891f104547e6471892f116d2246448889312792186493886090e72504439485f83f21852407c80f10be0b2a8e0d1c1059547de3878724a3eb03fc02a51af8e1e46ba8f9c0ff03a947c626086daa3df03d405851ed8e1e0cac8d751eb87a21a728f4c323078e0a9c20648c9815a15ba433d1e11191204e409886685970ae416547b58e221ce43da51e79246479649c88c4a3c7475407051bb8e2646ea8f0c9411241244e40788750665212e489884aa3bf0c6c20651dd8cca1e528edc88f124b249c49251d98df61e4a8ebc0e323ab204449551d38e721e42494c84b122624a28e8d1b91245062626880b6830b061417c8188a39f0a8c35a51cd926621128e5c6fb0cba1804368878ea393204c44851c78bba18028d8d1b101c520be493882ea38b1c3c37a91bb05d61c928e1c70f0df20c8439251c1a37a037a8dfc9391059245641580de902b205448a86c0a37b46e441651bb8bba18528dcc93910bd46de3a187b890d3205443482e4a36b037c8a7c2e5229e20aa8abd157227d46ce0fe868d0c2d46c64178927111d46be3798724a35b1b5418148318e721b6a408c811106146ae16187110e861b6a8d4c0f900b1469e1da91a58e5e0cce15d8332a347250446451a18e721eda8cfc63b044946762e780f50296076a3ccc53f02391e563cc86c50f29466e37e8796882b0ebc1f782e5229e222a208c41505d21042652cc61194a1f1465351998296465e26d856ea32b05e48c9c099023946460a7806aa31f1c0430043298652087a47ec14700d5101620283f90605203640688fca31b096423c806ca31724148c4c91f1131461e191821f230b0bdc206518388ee0554035518188e601b28bfc24b00d9214e4898852a2fb07e430b517b83fa1774309517984de1a728bbc20b050945d620c85ed003610b28b9c5ed0ca545c618d840ea2df243c46e516d8c7611b28b5c2470ce545a607880b0a2cf150436d516585ba1e4a8b1c02722c3098c03c515f8a8a11b28aec021007101e602e8078a2b70c94209515989ce455e36088cb22ab24e448b5153925e22828a8c2e510ba453e4a08868a29b009c03c513d87a61ce489e514b925e207a8a4c0ed0605451e4978834a28b20dc4998820a287154c374876691e723d44795141875a0aec1a58332a27f1284273513d8e2216543ef87b8a2771c4c0fc8302a2730f343a18344a26f11cc21b4ca18762066c1f746958e221a5430cc1fd0c31300e650861d180544d627780c90a45323e385870d191d30c61d683af186144ce183834907d12d66183831116b1) (ReplayFast.packedGroup 6 0x2c4c093812d1d792c4e768812b1d61252e2a184ff0b31240e368863f0c2a1a8a441cb1d16261f1c58c48358b6e157a3ebc2c3068911463ac87611f3d110e1ef82868873191436d4035806a122c23f8f69087200d4245848708fe3e447c9844302f23cec228812502563a947c784770b8a14e43eb445188fe122c2438f9102f23cec0ae822f09123e54228844f089a3a944418f8f0ec21954480892f106a043c450c32f0c824b42441c47f0916121c7c88ea52502460c7cb81b907c24b1a23ec25d24bd110e01a8489091611fc7ca84871f2210e423e8443024a3a944a58f8f0256497479d4443806a122c23f8f93045e12247ca84871f2210e423e844f089a3a944a58f8f0ec219544808903120e24bc499890f1142215c44188dd0abe169496984430b4a4a960a392a4a5ab08fc8c052d3826a151408f923f065e3e5c1f08374888711fc24584891f2a110c7cb83e1050e112e12e9294888711fc245807f1c3200842448f95090e3e4423e844b0f5648fc2ce846b0a86138496986a30c06110a969cd2b04ee0d14968c23f0451252e930894aa59f1904113485b9112216a965c2d503c94b262e087d6a587082c8ae52bf80c22b8221cc03508fe122c21c8f68922f245c3604439806a122c243847f1f2200d423f843909163e4a21cd2c3257e00d4245847f089e113411792c907be10e47c78761025a19544808907125e243c41a888311ba0de41ba8561058e12cc96592cd8276026405b52cb865e1224245847f1f2a0574228844d1e7604340488641016a08ac06283cf030510e61ef822f0912122c23f847d089e11349658f8f1f2a1d8432a8903120e24cc4878857110623741ba855f065e16942db8f970f56167c235843904554b2e0928127025a49747f752c9806a122c23f8f4a908323d442052bf806a122c243847f1f22170495f52c5824e3aea95fc0350916121c23f827b258a104495f84771f223d2c29c83df258e049409385730ade3cec37e80990f221cfc09052c7890e11fc2458f910a7212247ca847708fa19040aa89a708d94b1601a848b090e11fc96192811f214b0e95f8034a583108426d843aa57f122c23f8ea4a57b157495dd279117149264818933117110e612e8286807b108421c4035806a4924855403b807a000401d52b981ae07628ffd1730bda47fa957c01f24ed233649388cca5531094321846ca323191432186da806b00d48c892a9255e4ad623b92ad82aa49f2954c035090a4aa4956526d8f5649b2954c481090a464401a874b08ee4aa40a78f87243314e490c52a9a322120401a92b5221a12043ac911108ee1d2c0aa85cd25514ade46088499112212295ad19108ee120c24280350e9611f429c8f891f161d647c685c324c21eac2b9856d0b32050c0688183078a4a2a959c63f0c7a1b6a958c75b220d4abe87f876121f54ab67c487611f094aae1ef81a6a55313442bb52a581ea074a945c4f5100548e691c90fd091e3e0a941c31b081549562108447086d46fe268856ca3233a8c2428f08918b080c0f4481f86ee440424690fc86ef120c240910e835346fc4624035835242ac0d4928b250649540d4827b089e43fc7c18655091e241c87e890f11ba00d403988fd21f6113422e83771fca04ac2af85610b4a12cc07a81470172074c0ed8acd15920c6c0be87f308190dde0bc8135232501ce23b9190806b113c0d490ff0caa241c48788dd1106240c49988571032240449788351f06123c87e849122024a0c92a847d00fe39c4952881f21f6190401a8fe502f204d42a2811d002e11b201ac4912202190400f8451089a04ac2b084b306ee0a14039810d0122001401a8147254f035c0594377840649c4163823f06ee4a7e1978228903f4a940d48f8324aa4a0c03f8e71003e113c87f8655120624cc42b8901125e207c24790fd092244040a785c50a7215cc2b786fd254e440c3c883e10c7e0a1c12e929ea54f1bf47c1848f21fa14e42e28491220237146e3847d08a21dc43d592610b3205740be8179094e01d41a286db04ba18f411552a583523e0c92a928300fe39c400f844f21fe1954481893310ae24044978835103e123c87e8491220211f422e845f08ee019487d92a5247e440c3ca83e117ca01cc143523f8b9648fa952cf83091e43f4228844d02ba05e403a8fe504ba04ac087832f044d4a8e3d9859ea5431b1c3688796a53f14e42b9856f0dfa1e4494ec73f04554a6e3d5869ea5331bcc3cb519988de466294bc4250db54a563209293847e0892440c93311014a46192840aa51f16a42af52858646103292ac1a92516495481a83df025a049422790ff251e4a4487d5255a50a0f7c0d4928325164952948c655013214fc4838121121e0cbc4418371058e0622947d035024e3f928bbc25d22ed4a361639270a51708bc87f52898a8a048a92ac44f24aa240c4838933121e215c441828706ea09741979287847e088a942c1a920694a0e0d48f08a4ab195487f4899921e220a311c22f1e1d06a6227848524aa188c7c48f670caa241c48788dd120a247c44c890312662064480892f106a12142408f87089606a47a481791e723a8c941812502563e142e2853908ee460c8cc856f00fe3dd42598e17003610aa941c48509023e1c0bc8f3909063e2c0ae847d08a211340868091000a002c3208147250a3e142b092830966)) (q (ReplayFast.packedGroup 6 0x11e403f824700d94ebe9bc914c8c672224319536984824da294fd29f02214eb64938052a75717f421b42b5849a0ad29d4c08304a646029d3c5d310114e962fe843a8f7b202440387390f7944d6248937922694e8e1e687430f794cae244932a91ff23fc41653a18bba184a9cfc45908ca19ca9cec4d508754e6e31a93998d4e19ca9a9c49126a54e5e41c8456a6d311c49b453958986134c36d513f8a5a044215ac6a7010a086415882b5056e09c407e913ea293149c2ae40fd81fa45229c9d15311294e469858792a6f3097489b537187921f5a9b4c5fd087602bc0f5535f88e24d5626a9374a47f1bf43c94919a1763bbc9bc844f26d201fc72b935712324e249af4919a6ae4de477793691ed2123c85c8491217a01fc72b801f26e242dc22790bb045a4d5422e845f08e6089484f825d0bda48fc44e88951212452c32880750eae057448c523fa1763bbc9b4935726aa11cc84f807f247d4e3e3d58598a71b1d1c1a2538b8606033e06580cf00314e26239927ca6d34da47775383a29601da9bdc839104a01da9bccf691dde08fc9ab93791dde117c9bd90bb00d201fc72b9383003e20849c3d2f500f14e164109383912e45d248cc919217d4e060098054a6ff01fc47e537d847248f29bcd3791ddd4dee777909f08e64de69ab927ca2bf124c8af537784ba01e29bac44708694dce8a2807ca5730f5495c53719dde4dbe0a7936d88ee49f29b5c0ff00b54da69ab9362a6cf020c9ad5365a60e014a9b1c23f00d14d8611c8068a6bf4bec84f535d88e601aa9adc23923014d660a38068a6af051c7775355845a01c29a9c01f22c14d460999192a69f09b4181534d8d46167430184e108894d2e29388b4a693122c8555347805e00629a2c25d26494d0e296810ea683026400c533f8a0a076a99ec87d12914cee32a84530abd23be09992308b7b23fc47785bca6734c1c00c53378bee17fc36d53358a8a2462076c0ed124d4cce10c931ca65b451c296932d02194cc64358944a65f451c2968111265b003c436532b8c121102994c911114d4c3697a914ca5470fdc986526181e2014a91fd1751cad482e1358302a333007c03b513fa61a014a079c0e701e60c0a89ac01f00f144ce01390aa929b136c237919909b210ec29d853d0bee1b6a49cc027087d24de131914c926705c44868931801601da497c62904c61a12493c215043a0c0a48fd1390b3d240e3668902923b1c5489a491b88fe126a48cc493247d245e24992a2921b017c905442b883210aa217c419085d10a620c8428885b1064216433785760cda198c2bb0661139e38684e691eb1c3489f471d8e0e1c72274c70d09d11e9638487a48f431c243d047a38e121e8a222c41b0889044e02f81128217017c085411180be0442087c05f021d10f620d843c8883106c22048af8c3631fa086c05f021901ee02e807a859f0ae416742c985720b22166c2b9059901d602e807480fb017403e407780ba01da21fc41b087d207e1d6913286ef207c23f83769127124c930487d912621f2419c8931065222649388ae90d7249c43548879112221a41dc889107520a644488288e6f24cc39b48ab926622aa29bc8f50a6d234647a88d0918f23d4463483f91ea20fa47fc939122d23a649c893690eb24e443a483d927220f2471c8e9129922164748884914b247c452486d925e21b2008c92f00212356497890c916724bc471473792621cda360c91d0d8122c648d86c0915f2464360463391fe18ca29bc8d50a6d115e4588456915b22bc22b48ab915a115a437c8b308ad21b6455845685cb21bc172486b90da0b92405c86b05c900464058010a5f710642f6801b25f54536245805d22994886210922090bf1c4c42f51a18e2246828d9c713236547a63f491e8a2f71c4c8bd517d8e2645f25acc31316b11ef638887bc8f6f1c443db44b1884612c221ac42108691eee38887ba8c2b1c4c30a46198e261862308c7130c21184e38986128c2f1c4c30b45e1884a178221dc421087513be38a84ee89b3108426c53278fd647b289bc241233d323e3838c8e921f108489b48e7921e239a992c23504494c8e18180f326430b54058531f912e206298ec23503cd136623784d90bfe10ea98dc5cf232d4b9629e92e4a63303c498bc21900a5465e2379196a62b1164231856e922323a4488531388de4b02988c79d0d094c3e2378421099a111c21a52fd81e24bf2986c403260d4c2e39f8228a60f00b498342b587ee09cc15a53098432079a97cc08525f101ce03f8072a60f00bc18152fda5fa02ca982c08300e54c0e3a585e30cad4c06172886d124e214413452ff892614e42e2859aa5fb004c02952fb885a462c32952f981fe086402d481d9112207297bc1390f314bd612e8224a5e71cec978c6fb0f2148f6320923ca5df1134976c7610abd455617286c122aa21aa975c40b25d30c6c973c32501614b9629d86da903f207c243848922414b169628ece90e30b944498870a533201494c8806906f24cc41b52e3a5c604ac0968fb2a5c741040938feea39b190c11548d9a39a2362778cec91d6a04a477852e1841600ea96fc3e50eae2c6a96ec42308d910de2108436a5b742843ab90a8a5b308ac89cc2c322714b5e5268a5b0f8e295a46ec8dd121e226a969cf1f02563afa963c7410f714a063b08654868b0b0c1e583449627) (q (ReplayFast.packedGroup 6 0x126a85bc52d1155407630e915c9f9b0a1403d8f69a2962152777c41923fd395e00980589b3715140c5491988e64d52033ceef1ed2395c03381251232407493e823f26c6116c22f8477044a08a485b83c902523f3404c8019007e366a901c08126c1427e0f180b89ed3019c0928919203a3bbc9a48477216e11740948fcd2326057404c845f08b608fc112801904ba00747b4807524063bbc9a48473213e11e4a1653499dde49fc03352ad905222d293ac01b09164664901842ca2af086c10980192177025c18140fb81f602ca855c74b0ced418639f87d69b3f006405281ea9227207401c4871802602d226ec54328a90366438892c80cf019c48980d908ba116c26e8fcd0132464c09083cb01f2366e6cd8d9f01620b5499c44dd80ce41844109279112e20dc4898f6909ba3bbc06c8473213e106423c90bb08ee42dc02e852d021a024400280f9016642ac259848b0ac210bc32488aa80cf418441088371ed2137477780d908ee42dc09d80671f9a14b4087832f08be08a2899c027091601da85cc8a5115941868308f6909ba4d2403b5061a2663da2489ceef01b211e485d8473213e395c9c289129b3b006c93a842a9b3302349b149139cae3da426e93492331137648c901d02c23f34777813b123240740ae816b2326151485c40d981b23bbc7b49061213e13747e68735827649f226ec0330832017448c901d02c2137485c848f0a62244c85b85ab1b32208441288371156211c486810f034a069c0498735075a0c44070882b10e60cca6ccc919203a137485c91332815244e9568eee89bb137485545db902a50c226ec48b004e455c85b852d0af2246480e8161083201746cc8d9d00ee50744108823000a024c04a8837112e22ac452810f0e6a10ac216843f088212dc2eb915881b713748f840d99dde2464a328f6900ba418484f8e571232407400f80d92172123c0b5940b1042208c40d88a5104a211c2988837021e24340488093012a036c473841911561cd42ed90b70b56162c0d384e9075a244c46545db92323bbc0aa92f32305036e00d8919203a110401b803903e6035c06d889708323bbc48c901d1b323674455842b085a1cd42ed84b30dda02cc360815510e242dc1d685ab034d0366777891901b251967e6813b28c903667b49061213e395c06c90aaa8ef470c28e54758c4e4b2619792d0a2af465c77740d9923240740b08579003e006c20c805d1dde36646ce848b233220844118837112e206c4528037087e110406c9197216e14b4a0e88ab0856043c04a87350bb612dc8ab51978a7205549645061a32e42e47b4906126aa395a830ceef09aa10ec8308fcd02764b3696690bd83c61682830c919203a42ac247816b2332208c452881b104220dc4868005003e3bbc8ae932b041642f49be9060a32f4d5448c8f6928ea3bbc046806b0276465aa3aceef28ea513609d944ca8eb3bbca2491979f9a395c00f8919203a0584210805d1dde366c6cf90ab0836122c8cc88211046229499590bd0926465c85b852d1156189c23685430a82135429a51978a7205548cb547384c601ea8b0c49122c151ae23b814300d518f631e85c128d551c6131914d28df208c452932aa8db01f412e8226a8d715cc2b786fd0e761b6aa34c743079a1edaa33c3cb0241519603592f3a5e601c2a31c08128c3094c036545f86861d22a2ec645272918fe2ef863f2729516e8a9932aa8b34524a05945790522382a2ac64508d9514e0ae807aa5e708e40465197884211b42669197086a10ec2ba85cd0bf24bcaa28c48b289f05848cc544d88e6512e11c8070a89311cca23c08122fd51162e0856ca88711d43395441813204fca04543f8c52194aa06c103281950f64ed862114d150ee31d824127b550e601e805903c202e2a1bc4b3229316ac8a45435827e50ce04c8120a86324d43b2542fa31245d2a16d175217550ae43e86c0a8530594298810ca84f17342b6540388e2500a29ad337087514ce29985350976509646388b0a847128427384bb23ca232aa10c3410605507e2659336a83b14b40b0937b0219506e07b9306a5674acc8af5419a60e0162a0bc0fb01d60c0a469c0db10e2234aa0ac1a52827211c4125411827e48c2a07c05500b20864045540d81d20c0aa05c48f02d601daa04c4d101f202ca275c4eb0961501e31a915ea80b4de403d54038bfa4e62a00c01d00314ffe00f8036a3f711048fd8076a7fb19048af53fb8bc610ea9fcc22504524fde0fb93f5879209e29abc5a90ab5246648c93571dde11e40388919048e3bba9f9c479048e01c29f8c26b04494fbe247817100f54fb6058870501654fae39f8344a7d31224304843ca7cf18dc36d53db88ea4f6a9f2c23b2479100e1fb8403260e4c5a9f1c44104ba180c34e46398c7218dc9ca53e1a5ca1b6c31c846ca7bf178c21653dd915623929edc6730cee1e0435953d9a3761a729ebc549068604829d5c47127554eee24793baa7ab026c25853d3a6f201e29e8c817275f452c9d753cf88824f368fd914ca79709040f353c98a7a14fc3eb53c784ba4f1631d823b04494f0e08081daa78300e410181e68cb71dd436d45f988e217cc2fc843325ca15d432d846ca77f151c36d53bd8f0e4b763ba92e525ba1b6a9ccc635049a4e629ddc17100ed4ee623893b78bfa4e729dac2410ce54ece2fe9312a763) (ReplayFast.packedGroup 6 0x69c4228843106e452c03d8075089a57ce005810cabe302740ba811cabdf090caf6c14d00d157ae09692aaabd30b5c0f255e7845a0892af2c23d044949b6249926cabc7052420083a8abc3084c0f255df812e03a405a55dd8432021415b55db84ae18eca8355d98bf617d436d55d78b4e120424e55d588020ffc35954af88ba52baae9c30d0599574600d88b9116e22ec44b91531036407421655cf89061272ae6d18d038a4fcaae5c33b044d24e62458938ab93090411455c7928a1e92ae2d5492acd4f8e013914b22a64f8c03c55c3865e1d2c1d355c188f2096c03755bf87be0a2aadec52d02520432addc47326e94bb609685ab0a4e4bb2adcc01b085524e68a9914b004e24e403b952989c254a2adbc021088156d63a58650ab6710ac46e855aab634544a75547b88ea51eaad7c30b01bd12fe06088f481cb154c37484be81bb039417080dcab5b1ca43d055ab861a1c72ad4c09d2ab6062aad3c473086952ae0a194aaab4b0bf410f5285854a4a12ad1c3152369568600f8485293f527c01b559f81f2148aacec91d0a31566e25084baab3303e40435597852a0892acac5d722a92b2e0609422958f0c942074ac395962b1c3108ac2a3a347441665593853e1042ac8c6ff0df607a2ac7c34b15fd5636237843aab17122c49c5589890a1262ac3c171233156163c6878b0c01560e0ab80b8ab031b8c38e557f8aca1bf43c7557d8b2a0f4c3dd534788ee05640384b8b8e0e0c6405e886a9607119c9a3436996062c5c1a48b0c86af0d8c1b4835718692e265c58c0717120d245c64c0797160d341a98c06981b0934a664c05803e4e0c01c418985820b140c44b8b971630141af8c0caaf7333467d8171198d30460a883a4981755ec60c8c0b06923042abdd57b181a0d54603557b869e0d8460255798afa508a063d1390d3d030e06380c3003155de90b8498aaeb006c01b55738486019aab8c48500f155be16082c5016d55b613a8277060555ae3c28570aad33df48798fdf1267451c8a5848f1265559e2f6842caacb1a94a6655638e2a1c3c28e531fa2ea457698f915caac313bc224851aaabf11ac23187130e221a8aaaec01f00e9556e1e783cb24bd556626792e4aaaf204c36055558af623d2aa9c94111d9554614081f10829553e242807aaa9b009c245807caa97121424d5549a42e126aaa3c81312792f5630f8bd4aa8b12147ad554388d6118caa0c7130e221a62a9fc01f007154f600f94ceaa77025c058553985ea54de018922aaa6b0a1c01a91ff90b247faa99c4d10ae154c61438f69229954be9f7952da28a243285dc0b901660b0485d40d397f231dc3108c7e819b034c0668018aa5718a4241886ca4831eac920552982ba166aa93c31501bd54960a4952388020752a90c9310219547e296855eaa3b149c24088aaaa3712148cc4577804e11022b8c57108ba15daa8cc34106861edaa8bc79d0b19545631d8228aa2723742b05511910e2382a87c83b11c1543623c806aaa1703dc16980b0a75b02149d6550988be541e19d8228aa0b008421f550381320cec090546388f2518aa80c2cd237a038233cd1c303c919c6338845f0cf11866346861891ef20cc47b54ff817e0c2c06f882b105a468c8dc84e70d720b2aa7ec0bd0332038a39ec73b0e7a11b2a7dc3bd0f4553e623b814f0add53de32093248fbf1ce43ef878ea9eb1ccc90754f387821f5aa78c6e90ab21d9aa77c1c7071a103aa76c7290f4553ae374831129d30d8416554e78fba0f4434891a0a3ab1b8c06f91d50e39539639f87d7079244daa71c7c529c30ecc1f554df8d161eeaa6ec3b107d5536e34487b6a9b302f406f51f9822a0d122c4c481092e47e42c454d7876253563e783130e3a534e8ed83eaa9a345d497d9189089e22ec24d54cf890a126ca448078a99b18d433a54cb8e721ee2947c527251d4ab602e81710a624ab403b54958a72124c23650c5a18a392472a844900ce08d423f8dfb0b4246040418e391c26009ca4a50c58892019c862905f299642b477682390b424604041901b1ece1214a3f88b7229646640b0813b1f9548c607a9230a9971124a638eeca993120c24d50c580ce4314a648edaa173106c85c54c9a98a41a4320823f044a09747ab94bb923652248a650c580ce1124a5d94c70472460404185a1247a11fca6290c520463dc4a3f88b7229604ec8cc81611fa5531e11c81550b4152eea5d8066a98b0084a61d4bf265552ee010847f046a48f4a5d94c1888252fea2a891aa97b08d4235853f0a7a0894114826d0fad52ee3048ef6a97316cc24b547b8b9a51eaa5bc74b0ad952d6313874b0ce9527609a949ca96721b44808654a963206c6ce5467a8ce464a35fc6bf09cd52be2358672a95b04e4a55c53f0add52a6235856ea94f170c9c754a582aa01c2a51c545294304ec8c9549fa8fa1262a4ec17903a54e3e249938ea7074e0c40b549b8a5a15728cac13323294f9e33c86730e764f9aa4cc15d1125525e20482b6a92b055409d8e591c4e524ea3f816129234e0c45b548f8b6a52360b0948b890a520c24c548990522302a43c86d116d521604188fca90722dc8a59198a903058403b547f8b6a126285cd32b0c5242e2a3ec81d1181407680e8440a8f71e042b654798c7219caa32c5470961515645288baa863194ca16d24912354d2648491ff917e)))) (q (q (ReplayFast.packedGroup 6 0x398612d806c9b57009ca38444d889a3be26d4d1371b4f0974a5d4da58c122d1a2edd6772a95113685f966f219a11348c190c6889b126c45c94ab116e225c93c8da7089a39842da90a921a63f5429681290aba157c374805f1b4a36a420c84b50bb610b40008005283a3dca6d3d0bf219a434c7ea844d1cc236ac6d38f73216a05740b0962d204a172407f81d900b6015419192a3260e41ac1e183c707822bec5958b0904c61a8285ac485216a009c03b9163a29622dc24d50cd889a398403f902500ce458c2d785b5219a465c8635163889a39840338f73090a434c7ea807f204a0584b3d50d38276019c869936d218d434e7b99663204a16d42429679219a127486988b6a153111c85450d3a2961134730920320d63dcc24293e321a6458c85a53e3889a39849f98f73090a19049b180810d6a124c9f190b4acf312140b5947f090a59e2b3dc4992cf322dc8a58077004e42d2226cf731df2113481281472cc559de45c88972acd59d6350858cace7028c00c54438c76510a226c44d1df159862409660a52f007ca0552338a4e157a868c46d2157108c94b49138416244c8ba444da17e113495a90c6889b16d4b37844d024a48cc85484991172225c8ba93f321a1113691990a90036127c45c88b724f2225c21685e3089a42aa2edc55f10da19242ec872b0bb559c609d80991b3942ae91990a9083245d4868847904b24fcc09d8fd500be14b4436855f0c4e42aa226d2332152006c21685e3089a120c2af90d30e9645d486884790c6a59b612c8676a4673be4919906b2ce259b4a268fd4a5c304eca255233ace259b47ea923300ce126c45d881b25c148ce77c80d7027648cab38c0672cdf12147b9566d9df259b4a55d4ab204959b6b3688b72296513c7b9566d8936019ab35c44b229951762258284a553108423692a928b94e1e2429386acd3106c293848710d9599e2ca87b8a32b15148ca56658a7e04e498d53a588e24e92a41c485290651faa55c1472cc63dca9c6c4772955046608c938cacc749f49b1823f08be089403f806704ba54f473056618b5e1262b2fc4cd2b4d162e0b5848f0b56149c2c5565d890a51fab2dc48f00ed244e489889ea67b06d456346a187721ccc199933d0f451a6e35084650d35596604c811aacaf020c8c6459b89da166ab2ac7bb236e0f1c1d254f784de53da448c7291122538a7d6cfad02e2407ab29c72f0ecd3bc637782ca96272c4c77856518afa12fab27c5552b3559361b2864f0ec9592e18c9580ac9303440c651b1817a0c448d894dcac8f02fc06f56458dd60b2ab21c3130dbe0d3c39783eb112322443b256418dca0b2aad5c6e52b5558fe4a094ecac7b1cbc907563b87a21eeab1cc7c52c6f1ca43d2562d9ee605c486653ad82f605f49d6561f825201d2342c4910d09584ea4493eea9ab1b7ca6a560d8f0a15cab05c7330f4930363538c0c8047008c012886aabff0f1420755cb89164f8aab4c78d0ce951be4b58018a3c30c9c3f291e0a1f3134428d50a583fa09e23d7c7af02fa167a83ac02728dd39ae37a87248b1757fc2c548eb905223aa6dfc391082118f631e8f028f33246c49c88b68c7b3df4872960d2b96584cb0f8e6b1b7a36fc0398477205e43e429f814320ea05740b5879921e6005c050863d22bd41d6872960d2b96587c7358073205e3df4b1696132c1641d4ab490a507be58d2ab4d0e52c1a572c23b90f90286585287cd0e52c1a572c87c961b214943e687c961f1cd64394b0695cb00e640bc7be8fdf02c211dcb1696132c1641d409386412c6e525487995690b5e210c9555637933a255403089bea1f3587c73590e52c1a572c039902f1efa3f7c0b0962d2c26582c83a818521f258d62258f6980f63da414350f98a7211dc1f283df21f242943c285c302b215caae5cf0321da582c35a95cb205e587c735807f2c5a4394b0590751b7a36fc24d88bf10b2174c07f9635028e076ab1ac07f07aa101c1fd828b04064d92ae5d0e52c26582c83a947f0b6a22e445b88c124f220dc8a588492c6a3f7c78196372bd642947be807b04ba1904ae5563782ba43942da947f117249e441b88c1109258d47ef8f7d02d6528c8795635ac1641d429681290aba12cc781963502c23df2b1ac1292bd656f40d290a50122035c0a980b2ac5b3df411696132c5a58ce12e9244ac630b4410d81e4ac5f01fc9ac562da1ca52ec86d55ed80fe57b2b15c285061e0a1ab14c14300e1589e3c586daac3f587c7815625812602f40865503827a540ab11c13b00d5572e12195caac434d4c131961cab0f123cac3561f9efa582c83a961f26a643dc00f90e5090a112c03c561f9efa452c45b954b21c958767b48284ac37056423b9614ac330954036561788d21a8ab0ac25500e157e61f095f8a8fb0084a3e891aa32f11dc8cb5613ac161aba342c68500f14dae042936aac230d04111560f804e4caab05d0e52c1a582c24d560d890a3df2b05d0e51e0622dc8a98f7d090a4df487b960b0aee436ab05c60921b552e624185b30eb652e495dd2bb0abd58262348018ac0f521c24b56058046059c03b5383a70600dab01c565016d314e3e58c528d0b209c4888684ac03177430855ff91d620a403b55fd890a007c24d947da8fa00e2afdc52d02c2043aafcc75b06e949361ff924cabef05dc0e855f5829a093c034407582c2) (q (ReplayFast.packedGroup 6 0x5f0e229855aaf831d645a557bf81324c8abdec23504515eee0a592fcaf73532c34f57b781325dc2bdac42d2f67178c98e57b1896623babd4c3ff2f515ebe3878711100d5eb63678600a5f718a497d56bd84925af2bd5c179023d03f607e9364af53092415b48358eae20d2bd3c7090e161a02b69c2d72da510e611591cd087148ce2d59232af4b07dc90f57a38b8a49aaab5c1572ad55e862e98804af3f100409b81d4af3b0eb48aa579b8c5245caa99c5cf2a655e6604b84eeaee303d42689770af2f109400c579583fa185aaa9c7a52aa616eabbfc4832efd5e4e07c9746af2305442b8578f906e044abc6c64504495e2e07981d4af130c6c18157878b72127abc2c2c324bd5e0e09c81d4af03051c058411faa0e0cec09b846b023d457600d917504164572bbfc6290d0548be9178656aefb12ccadc577b85aa02e29acc23f26b15de638a87110b395dde11787610cad5dd60ee80b8aee718245555771829602cabb7c0f528e30524a38576d8ec204ac2af501d8042006c80e576b8fc24682bb4c89708510e8e1d4822107455d9e9248656aecb0f0c206576386fe0e4411457618e1e1482bafc6870b0e10f2baed5091f7d5d6e04b80189ddf18a4777575987c24122946d73508590de69468378aeaf0cbc08857558c52122443657538c5212244555159896e12d48ac575185ae054c05c80d70076080cb6d574f8ffa1042ba6c22f0ec252caba5c3c70f755d264438378ae831314ba0574789a2560aba2c1650a621632ba1c4812b895d0604d84eaae67178cb99573f88be4a4ab9ec22f2b7d5cee09381aaae43017cb9057398b4e3902a12c4a1284a566ab9bc22f0ec219563148654ae6b178cb98573384065cc611f81e6ae5f189c949533b845e1d84096933aae5b11dc0aa8574a86704eca19572b803611fcae2572980365712b93c01b09065712b92c4a122a95746ae8891aa643225cadc40f781ee4c82b91c39703d15c86296952aae3f0f141c8840a813b027400c571d858207a2b8dc47f090241fab8cc2552e215c5e16282c101695c562da9090a4af126c92b8284ae2745f45a3571182a601a2b87cb490c362d1ab86c62116915c2e5a497098c3e2d1ab83c2c10d961b6430081e8ae0b03a404b80b2ae070b5ca9d57018436084c18156ff827a0482b7ec3e10eb20dc2b7dc0c50605110e1178442adf3013428e56f781d2025c06a41178196045ab7ac23d2bd15bae0b296eaade708940f281e70c8657dab78c4b308515bbe2cb8802a597086c96556ed847a5a52ac1c2d72b055bae09392aaadd30f441e18802a50308bc94056d18a5a5b42a59c6292965221e443890aadcf5b5c32b56e588ee5b8e0a1927cada304a42ae51f1ada217343b8877d23e24e32b14c4772c515b861f285b1034d5b7e02f852d28fe5b76a9588b6adb70954af456d9867608f411156d790ae0a2aa84c243028254240384857a42a215a405c87510155b5604c813b01655b4e04c813d01615b4623b81430b9a5562b48c5452d215b3e300870303c95b361e2840a822f0f2c08b8186ad9704ecb2c56c9825a16ac97688d925551e2eaac856f0f164b92aacc5732ab215c2a1ac53f28695b1e2db96c587c6069ab61c2c103d54f0600e93c0ad835a440ad56bd85ae0524b5e56bf88922592b5ec3ff07515aee22e846b0ce95ae629685271c615ade241847f1cf15ad672385b31c7d5ace241847f20795ac62ca85970a395abe2d385b320ad4f8623a93e0ad0b1164b4256ad80425742b3ed67d2cc15aae29685271fe15aa62988165021d5a9e16282c302415a9606580c5016144b62d785b922595a8e2e981d4ad43178cb3f569f813204f416b80b6a77f15249df537184524dc4112569d83d6539433b569b88ce0062b4cc42b242f485c24f569788ba11ac33b569585ae07aab49c2d103d95a4604c8122ad1f11642328676acab1c540688302a6230c6caff521988ea1e340a89218891b1234988564f885a485caeb40ed810a03b2448c7c5112155461879550aa030c2ca8052ad891e4ab2a0ec12928394cbe02f932ea65b017c99647b58f6a5952b26c6f12c9d590e373964ca363065c8d855a98f9e590a603d5a903090d5e1ab8c06ad1b11fca3f51d586324752b45c30b29b1535e36f94d6a59b4b34b4455fb825257ea3d7c5cb0f5d53be18d94ee9cc311e4730533d878a4cf2b20c30d2c8158e61d99638abeb020cafa560b891615daae9c3b92c151b9637295d2aa0f08f4a8354e5870a5392a7ac3b929e913ae2a084eaa66b05e499a54a588ee5292ae4c63b2b915a26239843aad0f190c2f0568588ca19d2b41c5e32ced5a0636d82d903d545169f78b53a28a044a58ecb51163a1f3c5a9567facfa126aab4c4752ad159f690b842ca7bf532445c8241112e4f7c9ed567b818a062ab3cc3c304f159de2169217299159be31d8674acc716a4a8b562d896651120bbc13302ee59641e081d4abef1c0c30054abaa9210aa8fac8b92bad03b68fa80f1026603b495195f6a8e30b5c05c544581e223ba9f1c2bf057644fa8f5d1eb0d31498e247817126f5434e2e2856ea19b17f40f350c7829615c285fc8b728fd42d609f9262a1530084aba506b88fe56da812c53928893f5629f81450ae903b67ea805501da015a7eac02f005a03f4493805a9ee70e041c481d09df308dc19c826d0445) (ReplayFast.packedGroup 6 0x337c45b947f093a33dc6078cfa9aa7331c0b08d6a981f303c0c14d4b808200626a1d2b7034d34fe30a86a29a7b0b0cae446d58db21b2c16082550da934d61ef89629a2b0f7c4d34ccd80da117c9684cbf85e60bc416182230452190413c4cb3841651f257fcaff160e0d5458d4cb186a6311e13d82f105e60b0c623864104f24a1a656c27b1825311e16192d09827023496a4ba98db21b2c160824b26b61b5630081ea86a70d4c6598d8b189e1b5469c8cc7195a0bc417a8ba91a42006c8ba85ed231259f4b3b88bb1a6a34f4bc392231a7e34c44498c3703052ea666382c3058211cc11c822300da0a440f246d5999a1b54569c24b188d1b566a5914b18262b4c24286d5197e007c6ad91988dab2b4c6668c130daa04ec56982f305ea32c468a8d47084254da5cfc4d52b4d1b566b08d5319621b5468a8d468dab354c6ab86d50d960b0c160935d0b42093c14f87971a861d840968ba9173e0d245d64d4b916e304c6668ad31a9604ec6b04d4b9aa65a346a54c13982633326d0c477288d333656982c3199a35aca1a848519ee5df49444ad3890a37a45698cf71adf35bc571c485217d2b4e17882f5020a060c0b084850daa1b2c16182c1058a5f6c040895515a62b4400c801d00ee452c45b965d2e221e5c5718da0afb7058424297db197e16d4094852d1ade210c46b81a50aba035c2599716afb70584242916323315df68a590be95c70d545714de9982637a2b29c239294937a617882f5020a060c0b08d8f1a1237a4944d13319d137a68a58cfb1b3722dcae74d8f85865f6a67dd14b116e16e42d78d0f19f6224ca648d089b1735041a94d6fa296451c4984d6b82ba0b0c1628cc7199a05ac091854519f5358617882f505860b1408d8d9b2d4d35761268c469ab7502c0ae8d5a9a2b16d400d8d152cba568445c80d7112e5df4b8b4d5b85860b146a992891bd132ce66883531ab6345c2428d6f1ac23574b948cb29abb191c36a82c30582020461d8c092e2235ac8cd8d5d0ec22c3c582835104722be26b7c42124560bcc17a89190061356e6b78d41858632d611d9514989f08d4623c2192fbd310e26a9716986f050c5d2435386a6363c6ad82c1058a30dc65a8c3b1b16575c60480f9117212cc0589279024a452261dc4d1181130de61b8d8b09a233640aa956e986f356c68d82c3290633640ae81612d9635021a9cd8308fe0d4c6c58d5b1a3651fc46082c3058a20a441d8931226635040ae928886a717041a94c1382aa0622607c1451749302607c971697571bacb29435386a633625cec86105950d4e1a98d5b0daa1b2c17882e71756102c6bb91831b1616d45ce918d0f2d2eaeb8c835386a6022c5d5808c84b7096c9124bab85820b140a980f901612e9629f96a686a7356c1a985b51b1616bc6c7919701152e7616182c1173a2e94627834918852e9616182c1069e0d8461b4b9d85860b0461d8c4706aa316a1a9cd7705e20b9c20582c305822e7461d8c4706a60d445d5983d18252e7616182c1173a30dc1af835d174a60f46074b9d85820d241a6834b18122e74c1ec06101154f9e23a93e70f0e19c2c1dc009001a54aab7fc84303490cfe04c833f2dfd4cc60969330b0731c5c28e58378f0a019ac1ac815118612f2c19d11d0b56448aa2dd721116d3bbe777979b0002516c4805831a2fa58040f357d18c5250c2b13c73f0f25229eb1388a6ab1b13849ea53978a624e5cb5451f5aa3a47d2a1fd43f12125f42275c0a109d552de23784d92b1a178c2fb865125ca52da2b1c74b0ac560be010932ab05b0ebc434582b865e048aa30c47928c120d62968129106960a601090b9891242e29c9c02126564e4c8ba58278eae5f12998c7610ac50f761ee9330b04b108491558238b721272c10c0012985607e924943eae23093cb88581d8aa210a2c0dc4530b1960660ab94089ae335bc6b88302ac4f2444340547b89a251ea3bcc7792c4d44b62da912cb02f16dc88b5815846e08928d6c6cd23590e7e0a482d7073d1326264809b0165604e63f8c7b0c3e2fe2c08c42d0bc65a52c07cd9b024160361cb80b4a2f3180c8bc538389224e0a10bc21704220c0ab08c26d2c2124c60b089312b7955ae268956ab01711fc24c580981420482c03c01903f60c0a985d30b26e1601615781cf0561434e29c814b21a5600e3189158a51f1d6c9475801abae3872bffc1651e75349e6938d290db55ff62358574aff70a741498224880703c420157bb810a5eeabfcc75b0ac55fde04c97f5826602c2bf9c1612b795fc61c280b6afdf1514a8157ed81d24d9290bd21708595faeaf482032a7d5fa63c684750ced5f9e2af832f0e960e92bf2d7410db5545e248853102e2545a99cc16b22651b3e11a82192fbe4ccc0f292cb0e06180436784250da2177c9b88225013209b499c541b80ae506c02d57e3878e1a7abf0c13d23255f7e16081e487e709b41f982aca2f319048bc57dd84325bd2bc4c2c12f115f6e137925ea71f171c9c748fb8f5609bc47d57d9849257a2bebc9410f495f56a7b903c967b1e6c44187c90f962cf2bdfc1332f7d5f4e0999230afa322fca6457cf891e21b2be6d1c303d15f2e07981daaf930e14114524d8b9e03fc042924caf8f084413582aca633021498c5533829654cabe2c6290ca14e0e00f93828ab7149c2ad42d385a60c0ab6ed6dd2991))) (q (ReplayFast.packedGroup 6 0x146ac3ad1c30a4561ce4398732a8ef3644268814b0b9e5c1426484ef28ed61261e2840cb08f575c84a581fb03e573aa4fc021293d5f1e09d9362a9f304ec9f9476dae623ba23b4c1f7308d0fc63b486b70ed90fb61f882df07d932a63f19850986b0dac1ac8c3488730d0c21c4c3986960d941ae8c38994b53e46528ca918c95d56013967cae3f22dcb3056afa31a5abc9f956f7a3025abe0a7808cacfb502ca449660ab5311bcb3e50cb8ba6432aa7cc79b3091316e3e48c5a97570d545d54b8986222e221f9c23707e5523611a97c6a8cf06bcb8f54398b6a5aba966c3ad2b513dbe09d92cc925f124449745c58b8a3dba5ccc32717314d3604c9466975346345d442cd8de20b32399c3b90e65497601696f69acf0d4c6b34ddd918a3772861c6472a6942c6249934c8bf310842fc4e5d9cba019a833c47301ea051c26a939d213e1682810d1971cb53f46059801328713bd607a84d511dd397672e8ef49edf14e4a7c4e5da16239748338f6f27a640827b7d0b11cba49747e890c3291a3dba92ed75520424974861c5af0b6a396c8cb90c2a4bb04ec92e95891edd4976baa90211ede22dc8a590b11cba007ca45940b02ba497472d5755a1623974833962f810604d49b050b1a1625d5481050b19ede42c4013962f1cb61214c3a90c32cba3bd445c88b7106e452c4989872b0eb465c77a58739fa201dcbd0c09902765d6e2a2815d023958bebd088b722963dbcbaa902102d658babaacef526fe1174bd088b72eb6452c7e8975530d30574a5057a1aa963dbabadc07f028e03c47b788b722965d540ae817103a6172472d57559ede58be89990b0a7a7020cc3453cf8afa396a867c0270f56124c34f869904ba180c9e75067a0ce019c7b7954b003e22dc8a5957126a60974867864125263bd29e1c48f00ba452c436800d2815490602d938103ba02c2865c4072785430620d9754a15f124c920506583020d04b48501f8c8253dc1128cbf25964dc413b82750d9a46b4983975a9f9f12149e94ef388125e8272dce5b1de53db601394c29cb73db411f90c12c5e407c03390cb0906396ca3f88b9116e20dc8a589311f9e61c40409065126e42bac38c13b00d158beb178e5aa197396c865901f30df01fc9ac50cb847e432c860d4a5218161b622594baa197019c7b6848521955df645c977d116d432e03385b52196127445b8f6d22964a5412e914d215d61960b08b6ca6d311e49aa48dd885a23742af50a3a6d24fca72dc0671de6396c7b6801f2146432c864c44b299d428e7b680671de6428c72d801f2192407c0419065251b098ca6752658406225c94650c99cb6007c03384831de6126ca6788b704ba452c03b944f252605747e7846b2941428e72d92652192428c2398ef2a1933db4c3290c900ce61ae2429728b0d3051c9b0586784ba4a4ac32c4791de54996932906522fe3bca932ce5b24ca428c00d8067041657f47b652659de6396c1059264b0c7078c05a526591fa407c8c0822d00ce396c857891b00ce11fc45f88b7117621648a5881b24ca00ec0cb91991ed9527e23f949eb0c30f94226585f865e5722a39c49128e545ee346917ab0bb111c02a581d8bda18a420c9215112e22acc0e97c4b0b71214ae28001299d61663ab87610899615e11e822883a303c40a481d0a653583c9949854aa53117422c954d2a52562ac2ac6090c52122434158539f7641cc0b88f58ae475c8c0f358518d220f443db584f8c524ab2c26c3c9045161266528ca93091612e1e7827899531f2465458498f82318a654c7cf1951611e1e79654b08b1f0c62c4c5b8f821f1c62d5843851e0c8cbb258419df6009c750561dac3a01e2c1fc53f027e15baa9bc2430b410cfe2a4833e9fab54dc7ea57f589de1472bf8c5e32d115f6eb4485a10cd615d2bc8c4930d461a743d586b4af0b098c1435781828e4fcabbec837229624c2b3ec4db21a5596e0bc92f691f7124c47d55d18b6a51fc45c9279242a4cea80ec01b203a10b2ae0c1a7069e48caabac1412c2955be0b09132aa6f055c04c97f128692e860a3807f26b92e6e165812f107e21925ccc7f923ed2e260cb94dc859b0c2c166435797120d5c5d08b9906962e6a5d0c35d06a22e82a5fc7c116352d0659e8b408c6f18dc2f0529b804211fcae85289884211bca4a5287a2c2522424f47338e660cca93dc4750f02559285fc14701192fae6378beb0afe320a7b4c5cd2c1937c600f965a9bdf52fc8354ded84ba37a61618dbd846a088a6c8c14b01ea49ea6c5c837021935ae0a38d529ab70b0416280f12fe9355e0a693f29aa70b0416291ee9a73124c94d4d018f1a5e4267dc2c1058a5e0266fc2c104b20792668c14d2b813306a64948926a52e9609c8ba4996318d423a9494988703c4b8b48c59a7a0d4c16082c5118a3304680814722d123166808d3906a623146c88083188636f4242801f19a2225444f91892296207445d80772aea12640ae80d70b4a07640e98409029e32c2668c353188636f4adc84b3028e55ba462cc431b7a006c1608d39090a007c66880791042208c44b881b085a54fc2f188c499a309741318cd098870d4c07a8c42996337c42d98dec981f0974bc2435399620d4c1618c0f04ba331c131925f1a113346161925f1bdd303e1a9827b197e08b465882f105ea334466384851aa63da403d83df2296) (q (ReplayFast.packedGroup 6 0x2a420487f90fde1f940568571014603e45db85dd17ae2dd45f5c4210c012ede14a829f0d362f3408d859d010e4fcc2d08beb1f8e2e8e5db8ba306b22e3a5f5cbeb1cb53f1e9718c6f1f8e04b409385af1ff13f1e5f58fc6856304641588295053e088a5ebc0a9053e48940e4959897ab2f5c5ea8b82979b0f1481042b182322f3415882a10445484e2ce8b6b1cb52ec65bd861f176112c625887490db541a62108edb8cba1802670c711078e5e22158cbcd1db60ac467081e3168524a618b820f12521c72831c0a320bf5e5c30a4bcd979a3b6c14b905f2e122b9a82fc3c30e2607f4bc44bcd979a0a5c5a450218236060a5e6c119179a088a218c65f086211ea5e6cedb19c2078c1508aa501a62f345ba9673008f011c0184edb83c20a941538b4319c30464bd9828f0536088a457c8af18f52ffe5ff8ab2993b2dec3108bb48237603c08d4c0388d208aa5ffc62113cd2f365ff8c0319392f1618f8bbf81ea102a5bac1ff2ce52cb62ac855716591d1e30e8c7a82330c7c1e080f5081608d408c91ad04d65e3208cc3c101ea02a43a3818b078203d45638b750b8e04625bac31f078203d420582dd01521d1c160978904d63b6c99286432fc904661e080f501521d1c08c82ff0316493c230967301f200c23a3cb75063e0f0407a840b046a09acbc6874729e52dd618f83c101ea102c5639789235a53cc05490b5232608d422e846b0a8a0894a25829716da2efc3fa96bb19fa335467c8ce1199634140b5876116e92efea258b6d0e221c545b58cfc96db335467c812d19c11d1e17f82dd0582464c23387470a8e2db4b3986db03c607fcb434b6d88ce11acb3981fb04492dae5b58b6d177e161c5e64b6d8afe15f45e24b6b96da2dac2bd8b7696672b345998555167d401eb868b429f731a8c3574f579e0608bc7754edb878206d40c54e4983ee612a427c875109d35e648d94552b15171690985988b873b6c2e290070b864d622e2c5c520c6417c0338edb1eae009cb3e90209aef058449996fe8b8b019c2e28f568c7f1904bc845c5890a170c82f968d1db635bc2e28fb908b6588a2e2c5c3117222dc41b914b12623b6c7dc80992c461174a50815d280201da2e1d05f0b8a3b6c0338f5700fe401c2e190632d1a009c6b788b72cfa3ee48a58e5b02760264bad91328b8b17140444439898610e49ca45c580ce18fc82e85c51c9118fe862890f00ce417c31f85fd1cb918fe20d890f0bc6170c831863f20d25324be888b7045a5c842d0813b1f7118fe48d890f2b4e11cc2108d791aee4c6c72d84930c7e11b42a08543266d18fe6bc8d770c7d4c6e45c92790b86418cad384b308e6169c293927f0ab91716046801b1eae1214ae297811cb9170e82f85c50b8643122e2c5c520ba597c76d45c38b86396c0338edb00fe401cbaa8f568b87170476d85c520ba055426d93150b854bc60a7931aa58311dc96045c38a72108423b81552626136cbed856f2e5a170c39e92f08b8b3b6c8cb85c51eae396c9bc8066a95354acb3e45c580ce52a476d8e4930f2401c7ab85cf30f617149c68e5b1f72458cac3587b9c92019ca5484b32a9256e2acfc7812a6552a62428f56a6f3417c013967d200e01cc76d4687a6f21a1aa49c63b0482572433986750bf617d4985873f21561b6c2a3846ca6d71214a494ae380ee452c571509b82d651ca84cc485112a46248a59153117644ccac5857d0931425613792cea11f07fc00c4ccd847e3332842c4d52b3d249e0fb8278843b4c9411a978d08be190c10ad3370a6a1b6c38281ea80ab03fc9b5821d042a01540be817b2caa5d84493405581fe0214bbc81d92546015283cc45f2951032e8db83d3030a062c96380cb0241414e2b483950f29405e31d822699371d1c9b84c01a9de02d25ffcc9b17fe186c6004c9b8c42187c64d4fc7a072414c82a902d272639027d6cfad1e893d8e0a9825a9dd3091ca524e53803e244e00d89128edb423c774876d2132394c83c84731ec63f1c84a815509b614e4bed4fc79ec63ba41238e5320f23ba42d08147202e16d424f8ee902763f1c0a390170b6a14b40928f631ca641e445c92790aba12cc9d24d6f890a35ba7b1ce5320f23ba484d8f63210a4254c3d85a1024a054c09d8147089a3f1c80b87610a5a16d495d965cb0f708fc774584782a654da729ce531ec54216774876d232e4262729cee90eda426472991972129394e8428e53202d42162428ee90eda4264b2e88b9116e20dc8a589311f8e1514a50815d22664212729cee9308e394c03f93591dd1611e7748147090a006c77495c5308d43468999489301519663ba86590f0e4342869c4d121a561de0bd817d2e011db63b69084a963225ca585847a7e6426aa95c0012b89366ea958d9a8edb1db445c88a31042423cc3b8e53308e405c99c8f62b08f22e47748073308d61de2439505093215f46f88f628edb3ba4243889730ee41e4c3d9017028e3d8c9b1807f1ca6006cadc80f5085a12cc2f188ef1f8e05c460282030ed961ee84797551ec561dec3b8ee908e6111c26a908f1ca65a24010987b202e59f47b1587b828e03d484f8070b0f3063c04658779dd261dc5cf9078b0ef225cc3b8f63004e3ba4847967d26b2405ac3bcf63211e009c77485792cfa405c0a380f500fe394cadc84b311de02cc7e3809b012e05c4277948b0b4a) (ReplayFast.packedGroup 6 0x128425e4c9d859a46f4ad74c778a86166235ec6b70d7a12ea623c39b22c9303e05f80e297b70e3498849478b0e0efc1fc963711a2251a5e9c11503092f4605e81992b5d2f3e05f80e097970e248304bc78dd20b2c4328813118e24f425d86bd0ecd2f1625997f0978302cc05a82d702b52ea624284831d5901265d48bc100912eee314849111692ea63238ba91776012436c86cb04961804b614ba9975233c25e1c01f25592ea60248b8f1752331c655801f1bda533a5d4c353175201225c7cbbb009235745c74bbb8092313c5dd4bc19a8237725dfc7ab25312ef60e18c6297770bcc2109538975f142c28288088093012417982e70582087c9388cd88093361c4628ad3177e35f4c128baf0bc60124b8e4baf9b062eec1608baf177a08b40f24bbb8c4e2eea5decd87286223125d7cd87118a2efc6be8421175e2ef2024c04100922c925decad317792efe3238ad30db21b2c21385ed0c025c1c5518bbd98ee01249154bbb85864b4466c4b9185e60b9c10f970695a72b4c5c84bb181064602569cad3045a0b0c5d84bb5918a3712569cbb517762b4c6784bb1afbe0a4c1114ad395a62e4411c8b910586460414c822295a72eec6d98bb117222ef45698ddc977b46341548cde95a72b4c32386ac97632ec45c886ab19764bec6ee4bbb976223145c88bbb0bc650fa5ddd71d053a5b0a5dacc4f17212ec65698d0915a62e446f083531753020c5d44baf83be32fa398c60914c9008e241862912022354bd3890b10b6452c131892f22c201ec143962b076660ec2c280230e62571a5d3c3e1050d2e8e16082c522d12e465698d3d0d5d2b4e6c78b9115a60b9c179821f058249c2569cba317222b4c5d38d8f1a352e9e161847d174d2b4e5698d82974f52ec6c78d869747311c5c84b9588e658625c8ccf1198e303ca5d8ce8971f1b64365860104325c725c3c447121d2c3e0a6935c960b2c141a48b0e9707492424e4b818b2e0f4c06887b90da613ba5bfc3bb017a21a2596d011165a403a5bec37b30ad2dd638182c100325824b4d8b6f8e9242aa576c7c115d92dae1e1829508252d161e1829708252c2eb1f8920876b0ed41994acb878e1ee2457c3c70fca104a3a3c74122cd10c609498648813470c069433588ba11641e283c70b450ca63fe86b485bb0b740fd822285bb582411442278426079a0cac297278900fe16b803e8237116c234867682331ca42bf83bf2aa5011e1db8334808b15fc1df9636807f0c7c08d803f05ee2efa01fc11b02320c7c6708fc7178a0f140ca80a9007e470c2818b750ff61fbc28b80f9242601140f182dd1721011610f8b45179e1d1c5c1403f8152028c0ca811b008a102422d8019032a028c054811b008a00fc02388ae807f02b408c8195014600fc0548227023601142048fc703c60ca4289857108622c2a194cb7b17462e545c7827d0b850116194804500a22b0e4d48018881300fc0548195023610244578ac3096301345654409844e028c5e282fb19c2046420480470e0602b416080192f2e119c234850109612d9e23096169597072404744098e06078c08d822701520654056843516de471c9d095650811089e0ca80a902362b2c5858b67065201140289063044d2d9e7e3819501522b2c08c8bd5168b473430a4b0b83c246ec5ea4acb82361fcc20442dd97b20d645d3403f81520b7401f81c9230500fe16e811b015a104401f87f3161615c201fc2dd032a046c208803f0b9a2f2201fc2dd023602b42d28bb323060724b39803f01190b7616e80a927e61e543f987ef2542065408d8acb168a065430a8bd4968b0c7c025821e959702a456442dd82360b74204c0f508210b765e280a9032a0f147e38ce10236046407c832905ba145c28a85030ff2484cb9a8bcf03c62e8a16ec0ad05ba178c45785130a0210245b58b45177a2dcc5ed8bc30dda2b2a5a2c6e10c422df45b38b8715962dfa16ec0ad217a0b749f98b4516de471c4574b6f97622ed25a2c0ad217a144c28087ff16d62d140f18601238e01c42ef84591f712d165e88b6f17762f4c2048bc10dbe2b2e2a98aca966f00d4ae84b2d8b56169c8064b0b839a5d3a49fc93f2ba522be64e8bae88132f2c5e38621170106565e283c502320494b2c8194844f22bc63b4195832a046c0e684110fea04947e38119015a1024113845f161601c2113c1191f8e089c585c1e3023606540e684110ffa1fec0ee851301a510260928b13081208aa0cac125178a0f147e38119015a03d4b2c8195162641e4115419582322f141e2811b01ea33847d780f903292b7656e8e5d025a04ac7da4195824a59640568571217a2ccc0468b2d00d6543403492d303c62b742f68195166d2b7672e904d024e3fea0cacb0b15ba2d141ad81951f5942f685e968896674b6c599902b024e3f6a96dd0a11f9204a480c4fafa56a04949f986ff02321e5c39d92d0966704b40958fae965b04945968b32a5a7116422e859ea1db4b4c72d4bc582362f127e3c11b063e0f0c5df4bd7836a0f140c34bb784d658241154bb388b6119c2b74b758ff2470a204c45f2ff91016962806687f3161c25f42b185624b6c72e42b18eb61d64876411b823202b415891c30a2e145405483f908121fe43f78571014610149b08bb302362c4a202c2b10df21c3c16091c3080a0fe410b829f03ce046428b85030a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6abfecc55062631d43e997fcb04b321462a8c750fa6603ead5892323721b92c06c56b23355ff6ac080ad18d55f961b297e5190d5fe605f8c9cafe31cfc62557e586960d8c6258bb92fbf04541e58bcaafb7469c62557d186460a6c20657cf83c6188463c5291837e4a42bd9c3230536102abcbc31b0716102abb0cc4b0442307a6c3c0c10afa1f4c6c38313111e24944669760af132fec1528b2a97331bd45cc576189ce1ae438e563dac7a04bc41f887aae070aac3f4970d2e055d6eb8e882b29f905ce0838172aeab0c2cb225709820e5c22ba7d70304865cb6155808aae3b1c2c0fa8b7ea2b707248ad570d84ae1ad2b84c0bd02e55c0e15583c70fd24814ac981b92e061acc348925eae0f0aac3f486b4ae071d0c8db91390f6e496c2a280170d12199c35a56ff86360e2c20656fb8e2607f418156cda41a5b32b50c69903fa1a7ab09c4710bfa19cab06c4710869578e2db97f897af03145eb4c1b83be089260bcc171835556638a9760aa97584caeb426f84de605266fc1f719bd4c7e29e873d0ae949163c18c9985ae08f4af14c97867a576262ec5d12c19229e8a5862910da00348b0478b8c12229cc1744c1aab21e2c2608778985f0974616c23d248930ae64b8c990f9e31725cdc555173530663e685531755305e6158c190f82305a615c7c90f8a30aa60dcc2f18361f3c616465bae2e4b9423a84c90cb615d27ead80d0165345e23784db1fa9196622d8e9b047e01b432c8d17263d2df61e083c324bd196632c823d16f91966aa586592d865a84205554b8cb2116caa58e9b03ce0a948bf56c386360c8c0f456a18cb25a1e234957787820f0c1154b7d8cb211a45be81ea9a2f3a6c1238f6308b601b432c84211e8e3d242348d191a2e55dcb10841128c60aac7078f4b0ce6006c23f96a0aaef55dc08d85e32d0d5a76aa986748cb3196411f8e9aac2f53dc7a94659ac2e196474d845b00da5a7498fcf5108423d1c7a484250c02463c38181e504065b0c707801b263d5b0e00b804b01695a7622d806d0bc65a1c7aa969d1e860f847b18f44ad3b3d242108f4701023d2c707847f2d37006cb3f568788423d1c7a4845b1a32345cb1095651ea63d2cb39d8212ced585e32c8e9b2c2e0964b3956178cb23a6cb438f51047e585ab43ce9b08b61084116806d00e207ac0f396731ea25a1c7a1930905525a2e2248a66ad0f08b4234822f1e8a5a061c18228ace7079c74d845b00da11a468c8d172cda596433996211e8a0aa47aa83e11e855966aa98257023558fe120811aac57095cb4a561788423d1c2f689fc8cb3196422d8e9b2b33054cb0a4659ab323d1432c954b2c13022c4b155999e8a08fc32cc6591ea211a422d89f3045e3d0c74d806d25260a6452a465988d2119c22d84611a32345cb048e9b244a585cacc9621292608a432e86590e7e311e62381eaac2f3d8c74d56099e921094b1596172c123d4ab15c66514a9585e1229616ac431dbc3bd90aaac2f55dc3528a54ab3355dc7a4845b04b25594c1895991ea5582630895998c122942abbd5991e8a3d54abb875904823d42ae3c4d10ae956667a28f552aee1d6c7a694a51d3555deabb954b08d2116c74d806d25260a6455a55779eaa3d147a1841107c22962aa9c7770f1242aaaa5c2391d3555262298650a6af149c3ab9356a03b12148a9901caa7311e409d962327420232a74c141049e1682a69c2f705d2087aa5ac22505225bd2a48c0410c8a006246ec6750ce61d2c2f188dca41f16c4a8b4841819213ba0b9c3b7241e05cc420887aa8630ebca6a45d98dce1cac2ec86c095c712145715401a4f222aca5a855ea743094c912538b8002524202ac4470b9201529bcc14724f94d662429548a6374c2c33a5311a2664c36a44891aa5f71f943db52db8e5e011a5a9c1712b0e14c45a952c7aa5a561a95ed3372d01407e10595fc9ae308b476a90451ae240bc7a88485093641147a888b722964af4000801f203e390a95ed57122c2097494a9058a03f22dc8a588b9112e5294826848500ba106421584b301f25b54758852d10da189c986903a9ae308b413d8ed51ae2407c82c8f511b5640ea80fc5a123021084046813b203d362e6c58820a45722548c4893911761694c054d719daa08b413d922b1ae258c494cc08d2e3148ae13d96f52e32084c0464d71a53235c422d922a9ae30ce46b880c302a65c0a94cc22908be48ae0a98070a427033492e4645adea025cb80433d8c8a0cf4c2b51bd9266235a8b4c33904f13ee6487941f2b4d3ede31d84712b9217f4b4e4fb384165882758ceb11f653ec695e84969f570974799c247233d3ac67588f33090a126c45b914b1f623ee47d5914d126e097494a8fb6a17b007ca9f921d22c141e613189011216242401188d510b622fc49782870f96573a7dccf331f66552c45b91531f723cccb078fb0a0c70204b8c935b28c61b3a830c63b04a611e48c6927d2b9244dc1368299179619d27fdc4ed03053f1ea6488b7229644d27dcd4f71f6d3ed62fe96ec9f5f55dc8ba4fad80ba5f3a6f6c2b90762454466c41198aa606643e181189b1f155c1b68bc69b0f0c4c0c9c19329b9219e37183f910ce1c726c1c3130dc6065cb4591bd059534f63e98d3c9afb0c9c8fb4d41878e4b1a69ec3130342534cac04d1b879e4e2a66fc3cf2df5336637594e89957) (q (ReplayFast.packedGroup 6 0x10441ef896323c6374c52351e3889a108403089a7025a478a6e9c27b23ae11a4949808d009e276433c91b31ba6295a35dc27b0d6a48ba1b5d22f04f61ad49f986bb08fe126c45b91531172225c8eb827b1ec6104422683df12c611a422d806113e64cf452c867706d6178c50e967f0852470c054800100361ba452b89871abe10fa99ec96300c211a409d930a8d773d8c77486ba9ba7187c52846bb9ba6475c13d8411089a0f7c4b1835308d2442c2da812d134e0184968929304ba1aec1a18fed2c3e3e3235dc46908b6108caec86bb0e9659b2917d1d708d248bc81f8659004e619ca67522fa45e4b0e0a9845b2c2948be13d91d7089a10441ef8a54a3c74ad487851d7a3ae48bc8f192c300fe3e5c7c6929b1c454b0e75791e3a3ae1084961807f08924cf48f186b514cd4cf68eb825927e627d409a814d03861134523834b06ca0d7451a8a6b29ca287a961d1e30eda11a42308f1d1e2636ac48d94bb1e6222dc12e95cb226e1ad2933c01b26b210b430e8deea3c748bc8eb845b0106021478e8f131c163abc8f1801b085a178c01385ed29863cbc9cc8f30a45f48bc2108f06a45f116c9bc520988d2116c128969ca3c73c4c2338461213248ac79551d7a3ae1db400a93192381475e21096bf08b6475c9bf8f1ca3af09ec4ba86b5231a3c4c6d48eaea3831084b5f50bd841642f28d0c81b258545ee37d8600a15f269c519835b14b1042e082832f2272042c0ae92669de30204c384d5f817e0c648f1871c91ef0bb490443878b7623dc06e4123802e04741c3812299bf09141144c87890e009c0b58077190b504c9554c838ada02bc2b94c7d84ae57a263cce6b0cf1196e07a84d10296196a636c01b2c9d31ae49b948929913156b80941890e321c48d442c5858a0284aec4c4b8ba61fbc0e4851c988f149c2d495b2987f5a848dd869898671c4c61945438a865762619c70f3025307e3ed91af05d246825fdcf251d8a04a476c46b78d6e1e92139c273215d243ead3890f0966178c917856097db111ca0d4bd18cca1fac3ca4bc78e721bcc3ed8790977315ec4a091a32c6e0b8caaa4bab878a06bc2054b8986460a9c9084b5d8f821ca4a784655871e1fcc18d82972ec9008e011865494df08f4b184a6d8e7e1e5a49ec6f50c0120f650b87cf14291dae36f94d50e3a0b8c8eb431f8436016c18f81e4813b00b404e46bd819a035235dc423134e2964aec8c468bbb03141e98595030e46dca1a85d48bb302f41d88868835312845e781a90979140e36f87cd0e39081e1038d7d0ff2320a1f8c30b0dd60db48e043cb81d600fa196c7ef1af9081e37c8c3f0dee31ac3798c870d8a1c7c390832d16ba081c62a85dd068e0d541b68c4b17720f048fc840f17da063c35d8c9c840f1be461f832d16ba0c2c37b8c6b0e3e0ae437a8c790de6321c103836129d6217443288132346231c2ec84fb18ea154c3e88bc6865b1bdc635832d17da1bcc643851518ea154c2818c6d0dba1aecabc432d8e3e1c8437c8c3f0dee31ac36e832d079631541e281b5267a104c1a382cb06125e221e5c6f718d60cb43798c870df230fc37a8c79060e0d84778432d818a140c63684a10de6321c28a8c750aa61c8437a8c790df230fc36e86cb0e1e2174432881310e6231c49e964d09722ee419683f118665bec66f8c7d0c3a2fea196c71f0df230fc3798c87078a0f2c62a8c4b065a2eaa1f8c71f0dea31e437c8c3f0de6321c35e8c5506c20cb42f683f08d7b4cf41a3837f2fb517762ee8c330df230fc15c86f518f2321c3748b5d06160b2c42e88651026468c40888c7127a20f42ec84fb18ea154c07286bd0bda1daa2eccb5d0dd212cc5368a6f18da146c38684a1017e23d4274959b0b4a1764243852727ba163241ec6f9187e0c2c15c86c72e3a2f4463e8c7509f631b43868b7f03de1852103d1c3187e0c2c15c86bb0762065c41e8c6b0dee141c27a872518ea31b45fd870d0afa307c64383610fa22e248d8888f040e21aa60fd4ff068e0d7c1a48bb9189615acb13483da386327461f46bb817a03045ae850318d917768e18c3f0e1e0f0c1938d7d0d961b1c37b86f518d617745fd828f03ee104c18180f3031e02ec64e8b5c8bbb31e430e8c830c3231f2196c32d0a2a46bc63a87d1190d064e2b48192894f06c404541938fe24772098c131183e609461f8c8503ba5f3c5fd41318bba3214c128c3f094e24b48e48923107a24844398c5518ea1f4c18986bb0326321c401844d02622ee41c18c4b075a4692098c1a10aae04c20c9c6bb063e0b040548bb90342064c1f583ed17da0ebc1d682831866312c5fd8b2b19be0e140d98d5e8d770d8c0548bb88bbb3214c128c3f094e24b48e48c5518ea1f4c18985dd17f61aec8bd8c1f05065f946508beca2f717745fd8c85304a5f3c61f46bb8bba2fec63a8c5516ba068c6429825187e129c49691c90fa60c4c1f583ed075e0eb414197611865177663a8c5516ba068c6429825187e129c49691c91256204416087d306260c740ee8c1f0bba0fac5c483af17da30cc3b485208bbb0c4cbf294d917d9129e62a8c750fa60c4cac08c6b2ffa2d740d1871d0dc231e425381e117f5129e189871d0dc231e436f8c870d761adc38282c10e0e187c6418c7d0e2645ec2ee8c33075e0a04aa881e307de02fc60f888b18da21cc25391412fe2) (ReplayFast.packedGroup 6 0x145c0198a85035226429c3c9e30c365f344f4533d83ce3f8e0ca8fe30d65475e02680b4a0ef187c5344fe3a26e41dc33081e50cf219740ca81990d223f8c18d976506f657227f1cfd50c3e2ae47f18abaa0ef41dc735865d033246cc8eb897b12f21f044bb51d7833244bc84c51b38d2244da897c421009e112284cca6914d61f045385077832a1aca6e1c4211b6218246e14c97907a282a5e6c42120ee18248364195a13246cc8eb9099225e19743308425192e18445e681990cf2065499e8fd4a5bb4b74502533da03a494c30f92dc9fab3f544f552dd95720d9452b4f419e82255a961c4211df6182478252538842427430490a6a3af4264897865d0cc2109464b861123ae4f12915c4490a26014a8ebc19905260a5c33c8faaa25f42642128c970c222f340cc8469225e475c08d930b044a08a4a8c8297156229443e587c915262ab42888a64a3af0a843328a511f562abc3e88a650a222a4a8d9c293278944be234845b225e08ec33b512fa13206642348665044a0a64149829729ce44bc4f18a4f1552187c3e58aa522f3298c2888a90a25f108400a861b0c3a276c4f490f1889243a628b8052a153186c534509984f6012422d8c9720b62f342309492a0b7109430884211b625dcc6e1505795662aac819c61f13cd325e64b86a723864094195824d03c94096234845b235e47dc37a866e8d970b9c36591f6992f11843539179179a09ec024846108d21a9caa0845b084a2aac42f861517fe5a845518c0d08d2116c2128461277a1ce48ec4bcd833211a42108461192e2f346e186a72a812f362108db10e221c3c180871308ce118400b8609155a2ac43e087c90f3a2abc5288dbb07fe0e041ca8bcd24a53eae7d58aaea03b28144ff861f13ad3fb65348e938c3e299264bc25108d2116c7498ad32aa619dc2118c969fc71f1452b4fd593b21f3c4f44fab955a1f3c5284f9f88923cae5238a690f9e29aa749c27b00924822688cab715661f2452a4bfb956a2acc3e78a548abb157454c473192f2071454e455d956a1f34559445188d208ec114436b956e1f1455a419988420664783836b0332382c228929b1e390dae1b5845183323c4a1b5c45103321cc41b584691d5e009c2ae8f2517f65a322aec19908a23abc39880272cfa3cac2ae836b08d2116ca2084d1261640925fdc8b722964e1a2aec19923ae3b6422891d703320d4c00b8d111f3e3c942da968d117203e474992791d8a2fec296855d09662f027cfc01730313a4e00b80f9027a0cfc9f690aa9a1f005400b946e86d706647cf8f251e26475c76c8e9306d6005c6878f1d2d1a3f5445d80d701f2206c8548e0a9a1f12cc0cc8f9f1e4a3c4c6888d0f23ae3b641b58f1d0b6a5a3426b88b9215649e419f8ec517f6526a7cfc36b02ae0dac212842303323444687877908ce116cae3412388ce048a7a0c61f12ed3cce7d589c90346270a749c42103323c1a737c85f0d39379642f89d886d71cc41b582350ed91cc60cc91d71db111460cc8f1c86d711340cc91d704f60f7c20896088333475c0cc90490e6211443b6836b00c2090c226841107be269c09692b522390dae22d807102a611443b6819906d6449c8eb9049089a10441ef822f13e511460cc84510e623e5c881846901023a1400d8239044a0974148914d1042225cbda473188b601b411c845b00d601b40cc91d720921db46df896307be55ca1b5c19923ae412439894611cc239bc1b5876c8e630664881842508423a4c0408de50d4e11243088731225137960cc8e9304a63d8c6f28de708d2116c21284610ce619d437d92dd27213a4e123876d033237946f3910323ae412422d84611ec6113420883df1e66524c12e8e931f2e46cc8a68a51104e291c42c804f051219e430f8a569d27475c0464e6f88b601b403594611b7d0e261c482289a6b5a040f24659904252c4411445183321084874436b9a6a11320ccd1d708420dac3b684512742518c1298199206639bc7c094a502763f8a0ccc36b0eda114412994630cb206647c68e2300363d048c488bb2d1a52947cf419986d61db4228946304a619642428e931cf6006c7a08895113e46248a5881d117646649ff819909313a4e242836b0eda1144a3182530cb24e847498f410036529409d8e8d1c6e5df4b464e93804e59f42338461112a227c8c4922b2296207445d8e932266602c0cc90a89e830dac3b6845128c6094ca30846908b61094210842d0bc64e6c33982a90c2211244ed8dd38c3a299232cd1d708b640fc72386590036007c6e9842d0bc64e6ca61905a9ba7475c81f846708c24264915905688a30dac3b6845b0842374c8bf944b010211440aa813b21e11146961844d06d61db422d944b22fe02046e9933d225e114409d965d1176206c45c8897116e1214bbe8fed203a38da228c5b5024a3ea47c684512d1a04ec45c8f4124f2547a99ec36b0eda116c0aa944aa45f0584988512fa25e442cb958e8ca1e339bc7c08fe3a1e2523c7f151e3a3c60d2c1a78a06a3c727cc1ac8a5893df27bc4f98351143927be1a5834913dd3eae0cc819714993d5623482289ba7475c7aa91d7207e009c1b5876d08d208e435dc2250d630974a67436ba3ae09ec917836b207e1aec358986d0cb11aee8eb836b207e11fc24d88b722963d540138fab2ae10dae917827b23ae0dac35d8f63089a))) (q (ReplayFast.packedGroup 6 0x1f2455e819517f611a46c14f9f884208647cf54e5823646be21284212d9e079a6c1c22517d711a4c28874304511cc6a72873093570a8c4bc49a3934626ac5e3c11b084a108449e91c303d22ad414e91ae935731e48e181ea93471f7c08d84690f2a1bcc3c7873f073a08a24cec42517d51f7e0ca811b0332269c5e387df136e26743e887cb137226ec37987390f1d26763ef89b7135e145400b850701651f7e5e38195134e046c0cc87cf0fa61f244dc89af13761e543ef913d068e1bf437f899d1356268c6c1897d0a2626a25e3c195134e066423384250842108c00b9761178e26dc3e987c9135e26ec4da85650e2244f439c8ad3135604744ce8779215644e437f89a513460d247e48f651b0605844be8953039640625e3c195134e5d8408d8199084a108c3879773135e1f2c4da89bb15a61de45e35773832a269cbb080170aca145405957618332119c22d8573137215d43e78507136d5cae5598ab70f822ad2b84c7c715655bee0cc8017016202dc0e6850f0ab945c61c79170ad7f11a4230969d87865f8ab2cc45b00d60a7c0384f5785423d5ab27c4690449587e05e8c9cab2f16548db43a7802e02c428480b6832b06541d39285854211a47abc29704492d9e2128b66874f046c35a819487173d044b7419592ea10941c583a7053e36cc30a811b1eae2aac2349597308606549425597a67a40cc55186f51af93d5e14f86b4874f046c1d382ab0d690e9e23495970716046c22d8421240a280c0388f571db90e2e23497630236005c1c583a705560a945b58bff238635f437b80b697ff2ffc5514b6b884a108430082d985b207921d3c38b2c3e11a41d391af2c9a2dac112564d884a0bac191861520ad46be08d86b4874f470c19391af074e0f042095627833211a4112822916d61a441c083272af10e2e08d829f002e0e4c1c59627239e2ad405881990a2a456c55983c70f822adab13c01707260a7c1c58199016202dc287915b078e55e2b0fc01703860724b0f838b0161587e23480172ae602c2b04c2952649571e93096beaaf355e4ae38a9f0f822a72ae3c7c70f9a2af2abccab915761f0c54d557386f608a2aa8c9c9135e28e4b84898eaa3f005c05a5519884a1862a7fc1071f9153c6a788abd0f962a72a78c7d10f8a2a7aa72c7d10fa62ae26f2cde515721f4c54e54d987325f22a58d1ab0451526e55d87c5157150d60cc8de50f9e1f14abe8abaa77b066452c8a570f821f3452d957d149941769de905d07ca40629dec3e107c640228c2c40d20b70e041c98228a04b07144bb4fe38f9a29326f2c7cf0fa22a6a409c9970f9e261a346c73f22c917c63a495d92cb106561e0822a8237046c2f888130d1a199432e81950ca91c66532885f13b519562128aad10be079a0cac5f10d1a19743328ad302360654234845b084a118438c86210caa1c4439c93bd2aa645940f54b678d16184232ac65d0cca2b4c0cc8b990f921c6c6f2865516ce1aca32ac65503d5379621287130c2a554c6d9c2eb23092e662128ab110be27b238dc4251bca294238cc65d15a606642128aa10e26184430a868b2aa60bac17b8aa9081a1f24527468d902617c408d8195033210942108b9904061c6430886150d161a3484c84490e36188455387c115511c6e17b82eb0332005455c8abb0f8a1f0c52b8a9b0826073c930468d88d2109408d85f110261c64308868d0cc2089238cc19908422ab4557871b0e321f345328a930a26112428284f9132600cc53c81a9150d2e6640985f1023606540cc8b99155a3eac55789e50f821f341918ab1152648440e7896e97331094308842510be1a2c4f489eb0f8227b2409c4251026217c8e297cc902717c440986650cba47b40f34813a386046c0cc8017155e2e6455887c310252e6608d8aaf0be211a422d8db314a22e6433b970312dd36ce8e18199002e1f44409ca930a2a141c05a45f18332416c08d8195084a2aac42f861505e60bac17b902517fe17c452a8413081a554c2ae81cf12e9046e08d88131fc636cc08d905b10263f8c819864708422a8ca4d85d72869526e234845b03be19d282dc46908c2550482d543588b61184aa99492a06740cc5594fe3a04a0c9c52a4813823606647f191c31026079499e8aa30cd62ad453387d10a222a6299ec61d13cd3f8e08d85f11b67186c55945f18be22aca409c32b204917c61ea86470332108421187170f922fec5518ab70e221ce4aec85d7918a36ca08dc19915a63f8c99e85d7023607ac8f686ff102645e42f8861b0f922aa49eec7110e7242aa2f8cfe3267a175c08d91ed0be145e652b88f98c36293a409cfe30bae4cf408d81eb0c0606541c7941b0d65175e99e8fe30c0606540cc866504ae175c30d8aa70f9e1acca0d8a4e8baf4cf47f185d70be342a489789768baf4f743328fe30332175c55387d122f1175e99e87250dba4f740ee86650c8e066400a80170bae17c447c8813286a44bc28889790fa251baa1aca6b143e33661838cd8a7bb180c99e8257032a1acca0d81dd1fc6295c52785d727b9506ec2191e916cd4f760ca864708d2118439286dd0dee17c447c881327ba4784c2186a2a7bb28745238a49059a145c4c353918c3625da9c3cb8906462d1435150a9a152298a99ecfe308424cf433293870c3a187c5538aa514c6470c2858a2714ee0c24375844909fe) (q (ReplayFast.packedGroup 6 0x2dc124c50f016106de36593dc832b2ad43e88a988237083c0ca811b033210841cb81b704922fec55c863d04de1bbc552864f140a473c4bb426f89463792124c397041e09bc0db8a410562005c0928467024206642108249227a27440838d4727ba1bfc25141b7836e0e5c0cc87cf0562083c092819502362fec6f28b671f56186c55386ef074d0e5e1588017041e0494233826f0242065408d8199084a108452b839717f62964857863d16ce1d343ab87cd1f56293442589c307a616543dc86c50c0245e21cbc19514ae06de1078125002e06dc3ef42b1832a06641588a5714b61f0452c83970b120654158839714ae066452d87c114b2218c1078125002e580a1cbc199032a0ac452b8a5b0f8206dc52c42b1833206544318017041e0494233826f024210840e582b10f92291455b8ad3072e1de438189d50b82173c0c24779884a108421187792b0a1c4c554861b15610e5e0db8588856306640e5819510c6083c13783970562128e09283a6872f083c092811b002e1e541cb960284df083c09281950236066400b826f10c61edc25181ca8f6f06640ca826f10c6083c092811b002e295c52d87c114b2128e39f84a30f6d218e69a92d684df06540cc8425084646ac13788631bca295c7f18a5890c7083c092811b002e128c37e80b684df1d0c10781250236005c14e913904de0e143dbd57f016d09be1078125053a44e42348743079a1edc13781950236066435a8bfa909728cc092846708b6108408380471fb621ec2ba883f025e064441ec509130d15961219138853b119c00b81212b2e04720e5d49b0f9e1f2455e41b78236128c1078195033206dc1588794836f0b0437f93dd002e0494233812108d206dc52d87c7149a1594059829d149a049422d927d084220f40e58ecb024e3ada0e5c1cb12c520f62108eea836f0b0437f93dd002e0494233812108b610843e48d35148a15941a680b305621c0c0db89d48fbf02dc26885888eab1c4439c8ad3215516261078125002e02dc37e8195023606643c783a70e7234d42c48a4c8e070d34a7f43978332083c0ca8a570492159408d84a3024a005c1cb80b289471bfc39f83850f210e5e124812508ce116c2108017024229041a682b11f92041c4e881b7836e4174a258eea856311a414ec3990451092609280171a6a2a6c38887392f122b4c85586fd0dfe02da107c3970492128c0ca811b033211a42128421053a180436286fb17f60ac45168ab929360c1c66c8b6730a2218c7d5883d1096083c60d8fd4841f07d42108281041e41dc01984488563046c21081990492065414e84250c021bec5fd84a30f9e5d848e78978853b0e5c12484a305621f7c0ca8199084a07a442f829d0f9e5dcc3e9842510be15a47cf8702853b0e5c0f581e90492128c15887df033211a422d84210eaa15a42b5839d1a6a2a6c39c978930a20a7482e94ad25b11d561cb81e9049207ac0ca811b03325a045fd43978492128c15887df032a046c0cc91d317f61d547ea83970f9e526c5b38fab0dde187455246ef884a1084afb4397833209240ca811b0fbe0ac425191d30eaa37945fd842129ca0e5c37789788eab046c2108199049206543ef82b10946474c5fd863d03c20774bb087cf154a193c50246ef838a0a8c82e424982360924be68567884a108449e42498946066423484250846080c1248beb06d6159c0ee86f92961159e0cc82490946080c5f58e6b0562152c3ef89ab178e1f442b342498492128c158819908ce116c210932723861c944d586f7053a15b42e7905c849309243ef811b084a108449e97228493360c4d5824902361ad473584a303321f7c3aa8d8313562f1c3e882b10a96159e5158a9915461bbc66c856709f6219453d8a89118e128425c4d838fbe11a46c151d3833215a41cd86ff23a634d2bdaca992f131f4c55956418c4227827cfc61b152534d669a8a9f0f922a6a69ac7d30f962aea5f5d1ed13cd268e55b87cb15311d5638782b1084a108c36587788e630d24165470395221f4c55245898f8e296a251c1950946293c08d84210e06296469a863d0c9e27cc3988a570b12077431089d88b13293c21281e910be1622398c7030562119c22d91bf05621f7c00b85672386145405a470389460ac43ef81950ad2293452a8195149e1c0c52b91ed2f991c0e0ca81990f8e296c5b385898c362942251c2b102361094210873122f6065408d8199084a1084251893d17f5128e0ca811b03322964210863d0eaa1d642a5846708b61094300918f0e061bd4524856d143a295c2d287c12c82219446385c10972396c03384a309421622398c11b0e62092435a8d348e631f7c0ca84690712360c52c819908d207947358a5717f61f0452d8beb18350e26234838885631f7c3988469032a0ac44d18a5885630ac40cc811b0e9606545fd8a570f82296c5b38a510c3e3f547cf86b48563108408d8425127a066408d84211a6a0ac48e1972303d65a0614e86b49b070e5cb404d35832a29524d5cc7903d51cc63ef84210332046c39882b1047a10840cc811b056211a469a84210332046c1588469135639acb4081ea935706643e7874b032a11a45fd8d8329351cc623487310fbe268e08d879507130e741c4473193461f7c0ca819917f65d8439889ab0842417412a8edd07ca3b2abb9caa70c363eaabb0c1991572) (ReplayFast.packedGroup 6 0xc260e7897683e706643e0838d03e60f0400b841108260dfc97341f383321f0451687290e1211a4233801714820ee41c684111eaa0e444db812103e627a41918b45045507ce47b83550dd60c240f98a1503e2164c20983c513a2011c5ce88768b270ae41748325132e591442e8b7f0b2621a20f9c30906aa0ae41e19519168a2ab419281f3132e591442e887310d2011c2c9c0bf13a22a2c2c9818684df06c40ca819904921f0452b879b2e5655e4234831b04de2d141b5822a871b0aac4bb436b86360f041bd840e84df0c6c0cc87c108d2063c0de81cd038e27444cb89b7017a09bc52083c106f63d5c206426f8e520d6c023810702e621ec2c3883f151604bc2ac84f114f909260cc81b10f3655e40ca801714b209bc2ee85130492071c0594249833206c43cd972b2af2065452c82490be20e341b592068be317c40cc81b10f36065452c8249063655e42ee826f08ce116c23080170aea175427c85a3078a57fc1bd90208be306640d8879b2e56065452c836b11ed17760cc81b10f3642621e8c37b16e90e9e00b80b284df06c40ca8a5903321e6cb95826f06d70aac4bc426f8f3606640d8972b15a6065452c82490e0a0b34abc831b04de104a166c46908ce0bec1e08b6e84df073c4bc4249849229fc0d881990f3655e42829098849328bc1378249155e06c455c861f13d509be0ca8a59033206c43cd972b15a655e4234846708460c8c153826f0d6a104c20882fb078217c2137c18f037a07344e9961f133109260d8819514b206643cd972b2af2109430a897905ee0bac15581cf082506c60cc81b107a22ad43e18a988363005c0d885170a16470c05a41b194d6193c56981b10f3606643e182491522141c16685150a0e547a124c72903321f0c384811b0dce09bc28b85110a16263c27f91c314ea2a0c1248a2484df06643e1826f14c2141c52e426f8e5206643e1870904de2982166c70f08d2119c00b85150df242ac3a483c129de02ca137c11b0dce14548e184fb1312287c52f82498942072e15c85e72aae0b320d8c79b032a06641378511148d06560cc83d5032a1e6c3e2826f06d6072a0cac19503320f5479581b1032a2ae40cc83d517f62af45b38fab0c3e3f548978978832b06c40ca864f156906560d8819904920dac0ca42498362092454e836b8a2229aa124c1b1157a2d9c557870b238628bc15c830714d6092439284ff0a2e1b145468999195202fc0d18a172b5e0ebc0fa914e84932a9c30e89ea836306643e8824903620e9c1b594f1032a614436287250bb90dae1d382490362141c1b583d10a22546453884fb30a21b1439387430a2a1c944ed8a5d14c6262452f8a3514ca0c3c0f986e9017e1c3425082bb075a56521b5c199084a108c73586f5238a1454327836b14f6279c4ca8aab09f646ac374830f0e1607cc5448a3f017e0aec1d6834f10d2217416583e7a38628aa1d3c24903620e9c1f386cb0dee144453846f788d21184abe85110dee4714327869c8def299c4ed8a630d16374a365c51114e20e5c362872487cf06643e8842529e228445c083af15061c341f391c30e4a217c51286f715260ae41838a7503ea298428b898f017e56c21f3c199032a1774a7843a7849206c40cc87d1074e53c40ca8a1113920f9c2eec5dd1522193e1da8c788bbb27845b3861d15250f9e1d781990fa210948e1872510be289437b8a9305720c1c53a870b03ea298428b83e7131d0e9e12481b1084a14441d391c310be145450689c514ca287c4c4870b03ea0c1c05e8dec87cf53ac05e9150874f09241f383a7045a06c463c85110a2a470c28385dd14e2276c5b38dd28bbb29dc4e58991144e065cb0f43e783620f462888a66874f09240d88511135209240d88511074e27d42c48964876b19842b343a7849206c428881c512c90ac618884250bb25c740f8896f10be255a133c4250e3106c60cc87cf07aa26dc5fd8de5039606c4520874330a2070450290250b1225da0e0c4692bcd06c60d8819907aa1f3c397834f0562204c0e08307015228b20e0c1990bba379415d83d503960e9c4e883b1038258ec2c88a8b01820ccc43b83d110d507062ee8de503820aec4e883b107aa2fec2128c9712ee1624502827f076a21dc43c887510a622341f3826703de07d43098faa84cf21ac0b382668bbb37940e089d10762072c1ea8bfb0cf61a2c3488fab192e07d44bb8589140a09fc1da884f04d11626151983c85630aec1ea81990f9e37940e583a7036227441d88bfb062202f4158886b09470f4434586911f5607d464b43d183de06645fd84250c263eac0fa81f3192e3f541e8829304f10e9e0cc8bfb084a1c2c3868fab15161a2c309859105ee1eea158c1990f9e06c44e8834f076221dc8d241b18332072c6f283d517f60f4ca1a859529be1a447d58c9707a616540cc87cf2b2e2904a1a869118622e04a6f8c8f151606c42ee81990f9e07d41a782bb132e0c4405f83a68493049400b82b10946470c12444a385620d9c0cc87cf07aa10942118bfb1bca072c5b38fab0e16135c28484f12356265c5458a410622067405f82bb075a037c415887310d24b6c0fa89d1192e1a44a1a43a790d621dc8d3439787a6599a158c12503320f5400b80b70166470c6f285131e5509bea788a5b14b21f0c526420f9346295208dc11b2386046c1078125002e)))) (q (q (ReplayFast.packedGroup 6 0x106cba9412f825a5b1a076cd5b01d9048e6ae82b4820f109442f40cb92f2011e097819902e6032c2ae80470556048a023c107033205cc065855d2af204bc023846908220644b139469045106460cc81730196048e00a801712ee1f34a374107825e06640b980cb2af20f1c2ae8047002e0a846df96ff25ce4842065c2070a26032c09780470362005c0c881cb0822041c1b5837f0161041e0d88047025e06fc0c8899b0196072c7aa841102ba36fc1be81231376041c5224191837e057410380cb025e011c0c88411049236fcba7837d024625444b0810712a50926023812f0196081c0c8829b2c9d06465c48421002a06420dfc207019604bc0238421002a06fc1248b8903220a74208829b06fe300a124c0cb025e06c44ea81cb078a0ca40d8812f008e1044124825b011625ea0dfc0cb025e011c0d881bf13aa0f140e588f7030509260d8812f008e104c19189ed05d605cc55d846908b636fc33b91bb0c3e2ac20e5c2ab12f506fe10380cb025e011c210801517120644124829b1805064615581be8197081c097804703622adc1e381cb14560daca778a3f136a0a742898995020e273c2ca80ca820f06440838eb08397081c0e585131329072e1728207033206c455b84f915120c24388811b04f601240978047078e0c942079209068e1b7c3838425084202fcbaa885d10ca468c463850514f6128447a84bb0af21d3c56581cb0d8a1804551432582e659340974309825e06c40b98ab7078e011cb26841285cb04bc0d88173156e0f1c02382e508260bac19184252066185455642e582e625dc172812f059711a416542e582e604bc172829512ed0b960b9812f03622adc1e380470826109434a8aad064640ca165c29f0449081e5338173025e011c0cc820717124262103c173040e276c5b38fec8537484417586912cf1081e0b99099033105ce0b98a670a2e142c0b983e7058e547a0b9c12f008e06c400b8173058e0a6c10381cd8a2e073214dc32724222e2415589650556108400a90f0837f014c2244173825e0c9c0b981b1238628c20b9c12f008e2d1423483c724226054207412f832a05cc0df812f002e291c0e6c50b016905ce0ca8a570332011c0d88a5b025e2874375830d0f9a29340b991b714660d540e68f2a851b05c475841cd89f21754525854b0a0a292416581c7ab36231c4324173832a066452b87cd149a04bc50e830d0dd60ae40d88a5b0af216442ca8a4b138603040b98a3306aa3cac0e688f5038d07360ca8a57061a203c46541c78a0a29220b9c0c1032a295c383819917f606c452d842508461d0c8d5946930a21a2c64b8fab077607d417288d10c3623d45278701149104be8e18195033206c452d8bfb14ae2d9c7d5917903c2187c7ea4047808e470c0ca8047025e06fc0c78172837f145c5234173943a261c0b98a49148e13fcbfc8a4a82e7142c523412f808e04bc0e38507002e0734059412f808e06c4233842308c204bc17c82f1078e0f141e082cd07ea2a7c52289d50b3e1be42778a31151e0d549e7412f825e011c193840d02e606fc097970c837f011c0978469045207cc4d54173825e011c193840d08d205cc114837f08d255ccb7d4173825e011c193840d07225bfcb7d412f825e06c49428ab707ee011c1938015002e05cc97d87bb037e2edc8d641bf88ce11840dac17b0b3505ce234923d051a08ac097c1b1250a2adc1ff84670842005400b9139236e51a40bc923d023a0a7c14d81bf00a65a2a023c199025e011c18481b50f9a06c40b98d0e86130aac0e7855c837b06f44d0835b13e106f61b783591349011e0978199036a1f340d88195084a10845fd8a5b149a011c9de83970d161a9c3628fab0c0223e2023c195036a06643e68a4d008e06c40ca830914b504be0cc81b50f9a06c40ca81bd14b6293409783098b9246da137c7070632038c41591a30d7e21a2097c199036a1f340ca81bd149a04bc0dd8962825f06540de8199036a1f345268047831e011c0e28962808f06544e18a330e5e06643e68a4d134e42bc023810710ee21ec41f812f0ab2292441e83b7057606c40ca8a5b03322fec2518b8a837b06640da87cd031e06c42338015002e09bc09281732af21574a3783c72e0606e48ad89fb139204744c7836f049228e415d872f076e4b6caa888770af22e2cba594df0d222a4c0fa8a1082e706643e6826f024a063c2338017037a073c0e6811d12ea25544bd895102e609244b04173817a0f1c4ba82bb0e5e0d6c1db804702e621dc2bc8b8b2e96537c348896f03ea2572137c26f038e073c4a9426f802a005c4d781c328dd0926124913883e70f0418d837b081906d60d8819508d2295c55d83c7036a0c6c0f996ff2ae610320f9c19514ae06641c683090ab906d60ca8a57036a09bc1c681952df6295a0daca2d032a295c0da836d064906d60ca8a57145a0c240f981b52eaa265a192c9b704df070c4bb41b58332157454d819514ae06c455d83c7031e0c940da81bf081a27444db8557049229041db81072c790926234824883e706640ca8a5703622aec184855d078e11a442e887303e6265c19281b5037e10344e889b725b62904124c74306fa614411241f383622aec0f980bd017e27445c08a8a83e7065452b8a2d031e25dc0e183f1136d06c60ca81990f3606c4abc972b04921f0452b826f03e6) (q (ReplayFast.packedGroup 6 0x25aa19bc199066e032c4ba87eb12ed0cde186874d0536032c23487170e6206642ac8d6727ba201c1c4815b10ba1dfc08289fb149a2a7c33283b314da1e5c51c872704560cdca8c887715262184372861b144a078c548477f861a1cc40cc85591ace032c42e89590e9a056c082830d0e6206642ac8d6705361c5c06593dd100e1dfc233866514da1e5cb60872710d221d44b083ad066d21a61898943124656044348a4507661e942bc857b01a228da434c88d12860eb41f5834910d20fdcae94869946202bc540477f81964f740cc829b08ce296c3bf815b020a21744f9866514da1e5cb608a330e4e0ee419b88751286574c2bc80d1107d21767638cd51d92588441ec22f1ae11dfe0658425084633543b947318e2e0a6c065886310ba4f743e9883c8ab31d3414d8559015602a44b589630f7e032c189819b12ce257cac089550dc6248cbef91b90e622582186c0cb0de60c344bb896b03320a6c3e98962861b0c3406586ff12bd0c3606586f312ee1efc36e830c8e9b005c3bf93ed10d20a6c3bf855903b6359c065846708c24f744b5895312f61d341fb924f1ad91d3621284230ee61d3436d486992d61dfc00b80b30332032c37e875490cb0a6c4b1485d8536032c43193dd15a62a6241ecad314a91dfe41e829b002a005c4b1895328de06843bf8d531acd1dfe00b801528de1dfc3aa81990536258c4a981a10196119c212842308c21dcc9ee924f12f60fdc07a8d6c8eab0a6c4b180cb0f9625d43aa897a8eff0a6c4b180cb0efe1bcc0cc884b8fa625da41ec29b0196119c00a8017107a0414b5393d712c6254ca3781a11096257c183835f109e1b7437e8b9b12cd213e00b801528de032c2338425084611849ee86db12f6493c1fb8e5a9097005c00a946f0196119c212842308c202b437f896727ba1b6c2aa897b249e0fdc6f5483d81ea20f241fca4b0af6296a1c5c38b13d920f658989529063005c97447f5802e47ba3ddc2ef05f6102a3a6c467002e1cfc3b8812116251a2eb848a988a0f1bcc9ee44a3884a108c82b8bff0e260a9c37d8830854f10943a3861085370a9c06584a30536141c4ba45938de625da283c0cb0e721c44101842508462b4c34586db12de1bcc7a044a392f6128c283896b054e080c210801524562592283c19901961f1c14e89768947032c3f9897487ef1eec3a642a792ae0fdc4ba80cb054e1fcc35943f792ae032c234842507ee217c3f9905b28350fde4ab87472d7e0fdc19180cb08d21f848c243f788d2109423082a7051e39ba1c5c7f50afe26f2081c2ff05e65882077ca2d193a265a065c50712ae25d428391c1002a014c02b85130a2e032c077880316ce0e2a077c507002a470402980570a0203bc08180ff0a2e144c4bc80cb0f7e25d425187e9007e164c41e83f708ce11842cc83170e3a2484491887311d2212c41f8a23072e28c2425c46708c216645418a9f128e27241e28bd7081604141a394f516ba28e408a89ae907f363c60c883f146e26b41e0837f252120fe8d19651072e275452289bb022a2f5a41ec507002a470402980570a1a259a409caa50c3e2a82407c9e10c3a2a423fac5790af603444ef47df942e5464557454f8a9e22aa3e1c9e90c36278a3ddc5790af603444b447b788d2116c33781e30ce91de61c8877887ef0fdc4bb477988d2116c33a8b6a8e9b15fc4aa474788d2005423080172d42417c34c43f78a0e0fda38cc70f0e222002381cab31512357c4ca46f795662aac30d8aa28d97109430a450792ea141c4bc46b9a29e0cb2273c0bf105620cc8d1892d09ce1ae433f46bf85da5692186c30d23a256aa068c42301a213ba34ac42508421b7436f86e70c022a9233fc3190e39177618c831114ad164e37586df1459141e02387bf002a005c283879b0bba25942c9818f0ba6200c28584ff28de259c4b4857b0aa60e5c47685ba8b2725942c985dd0a0e1e6c023846708b6005423080170cfe200ca3785590a1613fc2b6896712d216642a9857b209519fe4b2859312a210842248033008e1efc3fb84f912ee25a4327c6df1abd17c61e495c88bbb259402387fd0ff20c8c28387290f7e109442f8ad30946108400a80170892164c019896f12ee51bc4a883190a0624844958941102201142ca895512ba0f143b489690af6303cae9818f033e2584205837f12a5165633f94fa8b2307dcb3c4507808e141c023859112f61f9c2ac89650b2710842c94559802a005c2ac459380a211222c8c97b008e10843f187e712ca11240288033002a005c4bb896328de254418985031256157640880dc8ab3258ca3781a312a1141e3f4897a86671cbc1d6834f066512ee0ca842301a213bc2e396ee832b06540238a588363011c0d88abc8947470410c84a2896311a4bfd44a3894625dc1fbd1c1002a0fda251c979008e25d4201c717084a1aa4308838a87ef43a402b43f18afa2a3a1f3c3ad069e0fa21dbced10ec23b220e5cba303950b361e382cc872f1f0c5dc438d82a231721bec1ad17a50db615584b086d71c443a3435b88f259b21aac44721090cb618c9646864b0d9461a40458f8601120c9c39d032506be0d78bda861309047db42e5864e22ba15ac2911c910a863fa9052853b1bcc196429b878e5daa023c74b008d092624590ce840f017c9cb41cb810a100a0dfc4833045064661b91f082e7) (ReplayFast.packedGroup 6 0x1204a43891a87ef005400b81a101562b0a1b1ca6914d6291c1898a610fa629742a99581125623cc1b1819b138a12ec28c436394c2108c2dd85792b390ad62918a4714c229a43e981990fba29ac2128423056a0d841a78a1f146a1c148d542b594c229a452387d303321f7453586df131219fc49691c903460c4c02984250846535ca1883eb138a28341d69229146a0ad48d5870107110d7e5698a4714c210942108a710f960ecc0cc83f714d2200c189835f06c6262429181a30dfa0fac4479559124a588433f86e10c02298a1b1ca6114e21f2c0cc805308ce1094211801508c2005c1b18a5d015613dc561859914be06842bd8d871cb627143b981b31ad90d8e18983b30f96005400b95811a7a24844968ac3239253840cd89c52fbe61cc51a435f94c229c41fb8a6906261f2c569846708461184170840314ba560449091a306be02a450f8349146a5f7c2cf89c5123a0fe452f435f868e119c22d8015002e2b0c2b7835f06c60d3450f89f5146a1bfc3328a6c8807005400b80ab015a2b0c1af8a1e85c310942118015002e148c37e95590db61cfc51a8349069a0b821fbc7cb03321fac53583e906ca0d841a789f5143e28d40ee89db0502088450643e98f9606643f58a6b077225248e4894311d21ca48a18a5d07ee538c0d183e887ef0c441f4c50f13110ee6b1c80450af215ec4e280d114bd0c1e00a80170342068c56180a913110b8650f80af1585032603580530192032c17083c70fc2456c5338ad327ba1bf4379852285c303240358a6114e2299c3f981990f8e0a7453442cb80a6116c1ca83930802099e038808a8197014c14a80ca819329ac02380c90fd2299a065c2cb00a50326535804700d603244ed826701962992133c26714d6011c1708a7114c2297c2bd8a6b0e52011c3df8a690ffe0c5ca8c8503141a24841de97d684cf29ac5388729008e1efc530826714ca0b8453487ff062e54642818a0d12420ef44a087a5008a15e406889c485c31fe4153426794d6011c065d0770ff2299a064ca6b14e21ca402387bf00d62984101832314ce2b4c3fc826714d21b7c06580c9124225042ca8045141a1da44e240c9ab5619fc50f8989019200fa065ca690dbe011c3df8a5f0af6032c4a28925119a140cad5867f05c2287c4c49555015a2972065c729008e1efc0298595019656b450689c50cf60ad215dc291264901ae0358a668543012413d841281970efc2c3963680d70c1c4ed82bb14d20c5c03587bf0ffa1fc43f38a4714d629c41d986df0e3a24b48e4943d14c60a84065406b860e0aec534804714d601ac1c4ca6913b6188453142bb93b6014c56984250846005438787f70a2a13ec023898900b2297c5358315017e1c3437993dd0db629c4393873f146a0aec1dc8389148e0fa414c82a3141a27d40f8880b22810fa60238a6b0e1e2b4c21284230de61b6c39f8a350d6a1994aa989f505060d2c2e1438980a6116c15581cf0822023c1ca839300e10c1e1838a690fee4c9c0238a6a860f080c1338717060e011c535806b21510c1e101826700a6108c3df87fd0fe21f9c2e38a4714d629c418986df0e520ecc38e8921128258e43d185950cf6283415a89c50b0e297c27e84f109de262452e80bb032e4752150c06b14d6011c3fe8a4705022834a8c8e9281970fa41b2836113ea078c50f406b80a62b4c22d87f10df619740cc93dd14e21f2452382ab039e0a8404596150821014e4b2806b0a22144c0658053060e1bec4b6430790ca25d418381990196109421083890f923b6c552438992ea2b4c06593dd07122aa2029c42508420054224805310be4e444b7439d94ae45e452786210e350e264ba80cb061b1094834430780d6032c3f8897485370b0437f86da80d70a6c4b18015002e51bc03580cb0eaa1f4c2c9406b80d6032c1c4856b12ce109421181990efa1dc4186895f060e0e741a4896105865f7c8d586db12aa25ec38a870f12d2219c4bb439d819601ac3b8877d0f0a0e721c4c06b0196119c22d89530ade1bf41c481990f0a1dc4186895f06be0e764278ad312e90cde1ae89f0861b032c03587710efa109421182c10db60c342689562861b119c22d80a911910ac653e8a790c3629da035c0cb08b60c34036806b073a0a6c2338423002a118400b896328de25d43328bd1066e25dc3df87dd0e0e100c4af83f7057256ac39f97df04422484c0689550b3e25748d189672ca20ac44b489510a022472201c30d12ea032c22d806b00da0cdc3ee897b0536258c1ce8bd112ee1efc3328017002a51bc37f80a9015e1e5c4a889670e4e1cc4b25430d81960c3420186f3071206643f589748807005c00a946f0536258c13d80cb12ee1f4c0cc874d12be0b0437f93dd100e12c4201474d8536258c4bb83130fa6032cad5892d2392328440f895512c25f7c4a981a106be0fb22acca6d04510c364ba855903320c343a680cb084a1fac3ee88650efe217c42e884090d302ac430d5ab0e3a1b8c51048418536032c233842308c20fdcbef81d90b3e02ac420897712f625544b3884b12d10fde00a801728de25dc4bd896107ee257c49f95aa90bb07844bb896d0c3625ba425c31310cd1dfe1868421002a571a398c3b3124225041fb87a48ab30a6c2ac8963109625aa372d7b514a9156606586f307110cde1ce91dc861b0c3419b83898eaa))) (q (ReplayFast.packedGroup 6 0x66e0c981830152014c234846708c2066c2cf81ad2fbe1624114419b80d6064c27881a10fd6128c0548423002a005c0d9819b09de0bf482f820f0716099e40986210c3a2ab2107ca912c822a6a0cdc06b00a6013425181830326066c28e41b380d613c43f5806b00a601340d084a30306064c2118015002e066c28e84ef05fa417c054805308d211840d9825d0d461abc1518224836701ac251818303ce014c0308f171e4e616c754419b884a1084057918f03d1032e0c18053072a066c06587f307d9066e0c18053038601ac02782a50119032e0c1839500a6070c0c980a900d6032c20887ef01160234030819b035f102c18d81e4830f38cc7448e431ade387a0c1c1930152014c2348183041e0454b0481868337014c0278115084a0bdcb5f861320ad061e0c980a90306083c08a84692aee064c0548183041e04540c382cb035e20c420541878306064c054806b002e06640cd850b0a2e02ca0c1c1b30152014c2308ad303061bcc3f583ef23ee1ab435a82eb0532240a0c1c1af032602a4029845b0306066443183930556099a0c1cad3036606bc0c980a900d6014c23384250846118400b87bf0fe6061c3b983f7006601341f886ff01560c3439f8771024202cc27985990306061456e80c50bda0e7472d834d1475061e03586c3061a0d8c17884670326118492782fb06021c540d780a908b6005c1cc838500e204840c380c519f90d8e36181930d9a06cc3cb84d117650bc625181e8836701ac27881b2841f01ac0298421002e1124285804d016506ce0d7819301520bc427b819903660d8c10744f78e1e06bc23387810f061fbcb1080492d4e359c1a9835f1a2a019a178c1af032602a408a819b03321e043c182f109ee58843dd965916da26d227bc2e7009209ec20542eda4ce51f20d7c42100d6014c0d7829b80fe11220d7c1af036e005ca0441b787ee01aa0d7c193015201ac02981af033206dc0e4851710c506de03584210892064c03580a9035e0a6c17681d50332014c027829d03360c340db81e685db0664029846708c2005c0dc820f10c62b4c8fb83ef09fe0bb4174873f0b3204840c6429b832602a40d7819900a6119c23086f310c606e42cf8053032602a40cc86f30336218c15586fd0846147427782ed05f210343c486b4835f01ac2519591035e1fcc0c9806b00a60fdc02681d515a6119c212842308c2005c27b829b0ee60bec927818d02420e143fa44f7835e01ac2788a6d061a1fac251846904560974a8c84f70bda204c4f144f79d563c3ca5d8f18830725f44db89ad030626c2278c4a30cca19740f341af80d606bc201c0530842021422441af80d6014c044804f009a02a4153806b002e415c28580b2832701ac2018511035e064c3f884b183ba078c5ff419380d614440d785050a2602a40298017033202cc0e2819307263442251d12f00a506be00b81af00d6144c28280b2835f06bc3f687f108061bfc2b4839b08d21564160846908b619cc0f084a2835f100c2b48053038a0e6c03580a908ce11840cc85d50f2a144427c85a3035e344432e912f03cd11463108aa8882f295c14189e8880701ac28980170a0a02d21fbc42108910fc60358053002e013405843ef8e1e1bcc85543938726564a19bc9ef14660cdc50d43ed85564812054c05308d202a43ee94e7044a06de33291ce815301ac029912f036e0fa40548bfe87d3005400b82f315a60f9e82f9056836f1bcc3ed81b687630ec41d789c087a3261c50e8a0b14a229344e182b906165d6a1dcc99906c226121c4c46708c21ea42cc425b8dd63364aa387648367191c0cc8467009206cc4628d672d4e353c1f289a7024e019c12d8cf086c71c3c379842508461b6c39f955308a210421afd2e300cd0aa602982a305521aac17043079412281c4fc89bf128e27da178c2fb05e2588217ac2f105990b8637781e4856b27745248281141d0a8600a801707a2079214dc42508460bd4180877283670b9c17882a083431bec186419b8d162ada0c1c6e11abd04563728807033103260e1840a818b031454f83f113a9031606289c90af6271a062c57f0b0e2a0a055c42508460a6a054c6fb27b901ae0358a610192291c53380ab036629a43e98313033202a415a87dd14d6031408a888f124a140a08ac015002e0f9c1f68ca1146a0d1c1b389c50e8647e456140c594d6291c53483130fa6005400b818f0342066c56189c507a60314281892d23920f9c51a8115030502a65238a61036629a43e981990626005400b880305c206840cd81a3158627144c480a92fbe287c4348a3523b6207a170ca710766298453487d303320c4c5698053084a108421183ef111e2494ac08a5d0dfa0b8418387152c421dcc2e182a90c020e22183c88b1282223c4928a6914be15ec35b871c85c3100c17041b3948e02b453887cb07660fa40cc87eb14d60ee41b28361129227d450f91c903ba0c1c4ed830f07dd02b656980ac8157299c56980c900d60d7c05580ad8fc6141c0ca40ab80d60324533835f148e298453487d3062606643ee8a6b056a0d8c281892d23920fdc05589c529ba0d840568a1e815701ac53080c9148e299c1af8a690fa606643ee8a6b056a0d8c189850307ee24ac479892311d21b7c4a7805308ce116c20b8015002e06cc05585731586155c1b387670b7e16ec81b872b0e5a) (q (ReplayFast.packedGroup 6 0x34401980470f7e060c799855d1256592c0d8c26713d1060e0358053084211240268047022902ee03580530842112402684a3008e02ec08ac997132218844c040bb80d602a42518047017603be4f581c9157102ee03585050946011c05d8a7714fa18844ee40bb807e1774029806b094610842248033009a02a40ca87e70a0a13e405d80470f7e03bc52b8aa515762a2c1d38bcf0e52014c41688e92c8628141518061094d03be03584a309f2011c07789df0c422a12077c06b0842112437480a9007e065401987bf1abd02ee02380bb01de00fc2ee80a9032a1efc05e8115032e038c419892d030629f455c8abb128e2a2a0c1c0a9007e06543df964b01d629fa08ac0a9007e06543df8a49149629644a38a5a81df272c4e88621137902ee054803f032a1efc4c58997130e266c4c6884b12fd02be24d938b2955011e054803f032a014c2108423008e01ac05780ef15a60aa405d84490b8e0134ab188030f561ea4aec86ae81df02bc03580a9007e06540238053002e2024289912f30c611a422d867505c102ee057806b015200fc0ca80530946045405d806105c21a94b00818300d6014c054803f032a128c08a80bb00c20b8435285fb053602bc0298061015200fc0ca8469084a108c0d880ee837b009c2c541b1815200fc0ca82a90bc616940a9837700ce396c2e1849b242e22dc000914b03623dc4a0590228363530c9438f66817701ac02981150842112402684a3015200fc0ca80af008e119c22d942708d202ec2fd8661036207940de85d30fce1d241c1834302b5060e80e803f01524b740c1861f13b20d944f541bd815200fc0ca8469084a108c077d4b1100502ee08a806b00a61084224804d006602a401f8195055202bc02387bf08461abc377808b031e07140d688030a3a48a45b384ef07a20ec405d8b59037a21840778a7c837b02a401f81950f7e24ac49688112392038c1dc83ea836302a401f819515a6178c21186a52bb2558c67a8d0b19da1694c109216822b01ac02984210892013402383a6815f01ac02380170a2e02cc054846908ce00fc05780ad0e1e065438f8ad321561d24035899d0d4a5804029912f076a079428884ff08c2166428b804708b6509c3df8383022a051cb6a8185018a0c1c72d81830362182488290391fce3e1c6b790fc836344848958fa320aa35bc8004183807e02a4557836514a10456029846708c21664054803f032a1a94154845b284e005c08a8bc1035a0b2a08ac0a908d2119ca2f40af80d6145c054803f032a1c7c4ce804708b611a400b98630ce9011e2108425231e1c0425985e3015200fc0ca8053084601ac89785050a16200c40483e90e2246ac3528661215607943d48377015e011a075c0a9007e06543df86df0cfe1c741898986808f02a401f83a50852462445d849b00ce06f48f18a42807f02a4029846708b61094210803f01d6060c023811505561fe43f4806b0946143414f8701231e112417a84f30cc2079418d80af0ae606c4af4840a853f01ac251803f053e02bc0f4429f853e01ac2519730853f03ac0c18047022a1fe43f4803f00d6014c2868421089213cc23380a908b615ccb9681b188ce11842cc80330f7e014c00b818f0372100403f80c5023a43b44d689b712fa0c642738c0e822b01ac0d88115007e03ac035805305f2070c0548183008e06c43ff83c706020a7c1c897b308160bac8dd9056860311a422d8425084219d48c742f9807e03ac035850d0152060c02381b10ffe11a42128423002e0be438091ab0162078c11442f980d604540d8c50b007d060e01f80a903062ae40ccc50b00d5060e05480eb007e01ac0c184a313d606640d881c98c422a9a0d8c05309460aac233845b084a1084230918f0cc21c0422482f509e64b2caf481e5015e103420589b900e21fa40dc93510b3203148764199807e119c07580a908b615cc057806b0306128c4f584250842133c3108aa70c0219840f2418381522ad2075c03f0a0a01aa068c51d2d62034201fc18300a606c4b83805308d2582401f81c903060f1c00a801723c2102c175832307cd00fe2348017033203ac01f9763016d0bc60fb869c836302a417281c903610a6e02984210535072602981c3002e072405942e580a611a422d82ab053e19d20d8c06b0946060c17280a903621fa45b3804713d62ae430f8aae8363060c17283c7015211a422d866f0cea5e5c212801720ae1854175840b0ef202da0c1c0a900a606c40c187fb0ffa01ac89782a720ad0b3600b80b503324a0a0c1c06b00a610840c1819b809a11220c1c053002e060c054819b00a606c43ff82ab08ce108c2308017016a02cc0cc831b1756102c2cf82f92fe9066e0548017032702d40d887f90e1e014c2348467002e0b0437c90ab0e920dec05981c30325066600b924283270c9c02980172e2e02d437c87b7133a0b3420582a5053e079a0c1c1c30165045621286f710be2ffa065c04f054a087a054c0530842005c03580a90326032c08a819910c6142c22491c323ad04560658193015201ac0cd81152f5e0fdc0c196210a1630220c1c1930152032c0cd8115041e01ac1fb86f30306267427f8053009e079c030846905e25ef404542f188ce11842cc874700a606b420182cb818a3ca47548ee31b563c32107c2c30e7e0fba0cdc06b03360fda0d9c1352615) (ReplayFast.packedGroup 6 0x46c21286110d52036433d8b672a321efc34a8183128a249438e83130739060e01f811b0f7e060c50c8a0b076653b20c1c03f02361efc110872929f503be06480eb00d6128c01f80450236109430886a901b254640c140e3833a01ac029842101d60114224804d0066005c00a905f05ee0bac01f811b084a1844354867b16ce546425187bf0ffa038c4f48ab9132e2a6c55d8a15062a1ca4a7d8945105e53f44e881b901dd038e03584a301c62a9c31089ea81c701ac02984210892013401f811b09461efc36f80e30e3a19fc18b898081c703ac01f811b0ffa06740229519002e0054035905f0192014c2108449084a1844354804d00660bac17e867b16ce038c2288b9881c724ac4088921128200fc08d87bf08461ca4a7695ad29f60b7c17183bf0af228444c180e3138213bc2bd819f28ce2e5a0cec0eb008a546403580c9094607040d8865513ae18844fe40d9807e108406c4045807e10840758053019206dc4ff82a3008a0366836906f08fe126c45b91532c163d62022c0c9155a068455786df01d606dc03584a313ca0c5c383803f0842046c3df846708b606741ea87fd0fd22a4c5588045136615cc2ab90d721c236dc23f849b117e22dc42c9153050e110438e81f1077a00a406c4045807e046c3f48ab10ffa2a4c55786df00a606dc4ff82a300d6128c4f283170f7e1094210806103860db438e8921128201144e683c528ce0b348c796c2833b03240d0805301d606dc4ff82a300d6128c4f28a510502284c0ce86910d5d06760648a51155e2ab4035803f02362ac440183b30a26264c0e4819d06ce53520e4c06b0a26264c02989ff054600fc21089b300c2071425389cd032e3b2a0d0c0eb019201ac25189e50342099a0dbc06b094608b48d740eb836e03ac1708bfe836f12c401f811b0f7e2accc078a2a8193072401f8421053e18f406481b72066077c50141c9836e0324301806b0392128c330901c839306dc0e481df20650aa60358017016e143405842a188d2116c37e87010cdd0a7e0358053084a108400b8647036e1124377918f23ad0a6e4f5828114b108864f6828114b5032606481b78c0601ac13384a30f850326116803f023611a422d80c9040606dc110829f0cea55941548bcd082e09f43fe8a152dd211a422d822d0cea00fc08d87e900d6559415481e50636370c150840b05364b0a14fc0c90406068481942218c3e03220f7c03f02361e0c2108d931b2a5882064c22d00d600fc08d87bf00a610840db81c915a6128c0d082a90d4a11244f589e91b86013436f89810cfe248c4748647045a00fc08d87bf00a6108c0f295d90e4e1d941a3836506de27644cf9687063603220e4c03f023611a422d84250842108c23090330cea1bec3c181e1039255043a396210fc246ac19b8d92839300fc08d8783020601ac0298dc324a6588416182e701960cda0dbc22d036301ac029912f05c106661208676832b1cfc968415982b23da20c1c9e9142a0a0452b41198c5241e43294115aa123ac2077c01708165e5c1c880b081a300fc08d87a70e8d00fe029803f036e013c03540ad85225e92054c5a721a1011e23f980b28aa110201fc047015a01ac01f851117fd00fe054803f032a02b438c8047084a2024402871f0176185430882f30f4e42aa05dcaa3267a2aaa056c0bb033203440568017254d02b6054846908ce00fc05d80ad15a61c3c0ca806b0e3e42ac3a487f708c213fc2cc87bf022a03bc0d88a9f153a2a0c4a389c881df02a401f8195084a02ec05687f701a2119c035846109fe16642348ad30e1e1c7c8558749022a060c08c86110d5218540f78619018a03bc07587bf150227745248a73056a283c384830f017e363420a41b1815200fc0ca8425017602b43fb80d108ce116c2b6842100d6112423084ff0b3211a4569870f0e3e42ac3a481150306046430886a90cf6186406280ef0e4e00cc07587bf03621e8452d8abd13da28642a98281212106c64a2882f01b904664e68aaf156229e408c8a92830702a40358421017613fc01f81950fee02b4233845b089211842cc846915a61c3c38f90ab0e9204540628017002a034406b80d501de1c9c019872301d6011c3df8603030619dc110820106060eac06e882b1282468c3d28a81151e2a7cb2889d48307014c21080a900d611240778017002a02ec27f80d101ae00fc0ca87f708ce02b4230859908d22b4c387871f21561d2408a80d5018a06c404286030e46060c35741b18c0602a401f819501761fdc23380ad08c201ac27f85990e461c3c56984692072182482a8183aada1a8a08ac37d00a503be054846908ce00fc05d80ad15a61c3c0ca806b0e3e42ac3a487f708c213fc2cc80d1031e2f4c79940eb894601aa068c0a9007e065405d87f7015a011c3df806b0a2e13fc2858999131e266c4c8898d13161ba42a983970e5224d42f687628177011c029842100d6128c224804d022a00fc023839d00d6128c05d803f015206544018b67008e03440d1880f15250346068806b008e03ac27982b081d700fc2ee806b084211240198053009a03bc0548195100606c4075818312562a0c4088c0e8363011c0d84183815200fc0ca87bf01d61dac4958347069e0d9c4088c0f29fa28dc4d689c70e8647e2077c047015203ba068c06b00a61084224804d007e02a40ca88030966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c6f788bf116e22ec42c880d22a6206ca82820b0c1a00ec06b80bf09b64c4cac185e31d921894117832d06320a14145982d105507060c181c9033a246c45d881b041600ec06b94a509b6055484f9312833b070401094c303d2067401081cc833b11fc0ce41e9a062006ca3e92671ea507260c1819b03923b1c76a891b116e07a448d8ed7199e11fc45b91532a0a22ec40d88bf10b237bc385820b0c1a00ec05f81ef1d9208bc1458285075e0f6c8da41ef8c82579412e953d1d3507a68a589371d3507260c1819b039200cc60941c988fe072480497292025072601081c91966006c0e6d2950d623d1a0e4c1c90836246c45c88b7242a0734001801b205e40c486097212e6e14947589503203107360e4841b28fa246c10188b9116e485444b97310bc610b481790312e425cdc75895092031072623f902b033b006c0ce947c83374ee40c1819b253640220cdc18303360706659801b1d9506deb4484b308f2168433b81250ac506c693783e124b10686b15811b2bd1060e7668183204e006c7a495fd090a067610197352cfd060e766818320160674105903b08e656649ce901b006a178c117849b117222fc90a88590ca60a140cfc62730cd06760c1819b8066064e046918c83073b347a4848508e6512c0aa9599273a40dc80d85e30bfa40ec3b0849b11724854be297d4823b00549a04011857a0afc008411b83f246ea083c1550a7e0392081c01b085d03be3df85d481d750bc46d40e5802a026408e934d019e062a071c7c50f922d3a06cc24f01190346a44909a8193005484740c58622176448a40bb85764c72055c47f298101ae37a84d30079014e06991bb302501360178200808b542c983403fa62235e4a5d80c107764c0200bc36104b5005601f811b00d6005400b84a30a221fac3f1850b00a60ed406281e4802f005c36e804d0c8e26740228aa280a7005c0298aa70dda29fa029c0170dd21b9c53b404d802e1b7400a870f00d600fc08d84210bae42ac0228aa3133a1dbc2858ab50dd229ea022c017002a01ac376850b14f5005e00a803f0236011400b87ef0fd6295200bc01500d600fc08d8017009a014c3f2850b0325014e0228a5900a60054387806b007e046c233845b084a1084211850b0a221c7c27f856d149229344028a4b0942154c8d5870d0972435c6dc8db71466230c855872f102a0344303861114a1014e00a806b007e046c233845b0842118428887f90fc6293452c850b09fe15b4524883f0b32154c875404d802a145c035404580d601141878311094600540358517130101160228015041e01ac02984690156013c02640ab802a00fc08d87db0fd60a9c1ea80bb002a1bcc107870f007e046c4ce876f03de19ac0558336808b0054387806b007e046c234846708b6108402282c10df242ac06485110fc61d24285856d01b218f4b1f83b5018b119c230801500d613fc2cc850b0a2e11a4160870f0df242ac3a4803f00a6108400b80b3044a09741be80c521b2438ca5d8f7a81b3005401f811b0fc6119c035851108c213fc2cc85170a16014c25182c10e1e1be48558421002e191c2b381e7016601841a18bc1035a031478040c9808a0b0400a870f0df242ac39383d500d600fc08d84250846144427f8805071203448d5806b002a142c28884ff01921c34212861108ce116c2b6803f0842036487790dd1b8243d427184e501c6169c87340e3952628e430686072f39036603580150a16144427f80c90e1a1094308846708b615b428b803f08422aac30486050c1636b486c90d701b228e44c78a75075a02fcb9240d9807e10842d390d481931094308846708b615b401f8421151a29cc5418a870aa6435c30490ee809b02b4115404580d6005400b81cc802b01ac06480d9002a00fc08d80e5100213e4210804d08b611a4022866f01c61c4cb0087a721561b74289844900661efc38140e5809a011401f811b084a1a9430840c9809a036400a803f023620245b38802809b036400a80c900d600fc08d87bf00a610845568aaf14a21b7c18980e51526112438e8033009a24ac4c98811034653f460789cd09762a1a072c0c9155a00545288313007e046c3df80d9155e1b7c03584f9150e1c7449191e51956141453c40e3808a191c01f84210bad036600a8045019207bc06c8a5101c60b041618a29069228f2071c0c901b2038c5498045007e046c3bd846708421184b1093dd0e2a493c5588a870af636ea071c0c901b200fc08d87f115550366022803f0236040c3654015808a00fc08d80150fe6040c06c810723762ffa06cc03f023600543f980c915550056022803f023611a422d80d90fd219d4337801503be415a00ac0d908b611a4022803f02361fa433787b7078e1c441728425002a005c083861120be1e9c17990ab05420aa402981c30ef24a4416640d980d6014c210819b008a032401f811b0f7e109407187b70d4a1ff430880d9155a2abc4c98a7915261b7c33f91e701c9038ea8f80d9808a0324035803f02361efc2128421089200cc28284f30ffe1a943088aad155e264c3278a86808b01ac02984250842005c224804d033a01140f1918f0169011603584a303d203ac022871301b25464234929d0155036606480eb00d6128c01f80450236109430886a901b2038c077829b0fbd03be07780c901d601ac251803f008a) (q (ReplayFast.packedGroup 6 0x42e085818305be0e74a5d825d26aa117c992439d888e086448d88b72352454c00e932b2c2d0b7e16f81828733124c1bd405b89aa03e4910805b2702078405a43978c0618fa1c9c15d04ba42c204ec0f92da5005600a809c8723005498f40cf802a033a1c5c0151a350e2600a9806819b005406640c3802a030a1c2c015280d0df600a93e086f70054939436f802a4ff21b6c0150e790d9e00a949486c70054a6d4337802a367a196c01509b90c6600a9156862f00549594315802a457a189c01522d90c1e00a8688860300542364019802a00620c1c10b01d2060c1a98df719aa0c0432383071d36022c013891b297602ac45b825d0c06452c92f86412f223b4c9dd8eb1061e0d0460d8bec861f178491084d308710c1e074830682170c0407481831bee042cbee830e821703a418081831bee0c3ca7b830f1d963b5c3148ec91d36009c02e8ccf19a611fca6494cf117222dc12e93331b7a485441b81732296454c99285e32266582cac584650ca61944b3f860f094a160c1db87610ea61d643af836f000a22c47698ed9021614da187cecb1d363b1c187854b123622dc8a9960b18d63b5c3208027299e0974112822d2bca3b24ac588b9112e333c669847f0bda044430384290ea61d7ca12430f98d63b5c3208027299e0974112822d2bca11fc1db8110861b50e48284307860e3b5a16fd4f703060b7c722430181d20c0476a43079eda3a6a180c0e91b523a6a17cc91b117e238c45c88970eb616cc1f081b10fb2188430f842d000202aa17ac01519610b361278069043233341c192708577511c22f823928c63bc415d82cc85e7544c21442cd802a4d8c11f8ccd00da4b2c22f822526e20f2436286d1260e18046cf42bfae024d92074c281230603a2158d52d277503a6074891905e9045635488fa81d30a0417a80e92e22518436740e981d20a04b8c40e985e603a424281152016409c80d9037207620f41704115822a61b407441158562045415f42b185e60b3415f40e99e920bd414080e91e9a106ca308f512c2e532445b824b2e423bc475840e985025c641588f491e9a0bd414080e92f8e3ac2179c28123190ac67a18f4d05ea0a0408a82f32a1a04ec15842f5830638ec7078f6d30da391216fcf6d1c1d0a061408081030638ec7078f6d29ee391215ac7590b5a2e0c32b429ba75e22da140d2b505360a040468115056a35941a9820c856b0ad41218641004e1aea15ac3531a32083600a92952dea09dca484115b08e3d8c15a820d022a40eca84903d204e106475882bdae4222dca644115857a14b408a42bda61a0174b59893705790836b598f491ea63d4420d849b041a22da15ac2b5206d0a06140829ba0163d0c01394c330da4052140c281011a0a6c16682df05ea61b400a8d6506a608fc94a809d259655b217ac0151e923d147a8847f107a1d8424d88b9242a195c2f197310132352a166c2f9059a358c81e901b05ea40da166c2f9056a0b34b59849b117222dc90a914b229a24dc12e90592e5e4a02166c02705990be67a48f4d1e8a3d4c7a8942d2e6d0bd6151903a85e75acc7a28f531ea2126c9249736836f09642fe81b685cf12cc172c0f92da90b36a619022853753e4140c08d1d620a6c16693690502402c7a18641004e52ec98880ab04ba05c4301979120210a069b48eb105ca14b4173901b050240ea173ceb130da14b47a282811ea10b969b48eb1206e3d340139311297602ac0b8825d0c0618fc82542cd85363ac4166900b1e86403c2e180270a5a04ac054901105c61db41248641299e097405586032f21092631a824885c71d6c2d992bb2b110b3614d82cd05be0b8c813901b20763d241178761090a0442171ceb1011a61b407442e18ec204462f69767093503a600a852d06a634647a2812b123622e4320929525a208fc41b827704ea4b2c197811106064c1c68d809101d21af216fd03730da3d32166c29b011a0d4c12382ca84931a9412440a982e202a2165c635053e0aee3669370853f005489b92cb04ea55b468d921285373ac404682bb05360a7c15fd00b202a3db47a1429fad660a7c6b1903d203640dc81d8f4905475cdc1179078853f3ac402f841b056a14b414f8f6d1e8a5d347a8429f8a5a408c82c8281825608bc140429b8536402c80a900f2026106ca2d891a85375acc02f829b207a409c80d903720761064296974c8537017c20d829f054614b415e974d05363d4215ec41b1ea6009c48d94cf11720974b9788aa85770ac404642b59e9a36ac82742b186a6091c9f982ab802a44dcae492cb07921f5c13c86cd05fa5784052980685530f3c8fe8278854f326c11442a39e8a0a6c81142a1a6f64d0a14fcf4d209e0a6e8b1893685031d84223890e84cf149c2d3855e84b7178c96042218c764c6a107c24f268d08367a69721022907c612994a483df130c9ea41c98afa54120cdc47328f25a220c1c19b03060724a7b802129863b5a0e4c19b29ee060c0cd827b0042530c6b98f530392178c0f4d53d26220eec6f7860d0042530c48d88bb103622fc406870b007e09a4106885100762e2c31241c98306066c0e4802129863d4ca9e825d1aea0d4cb4484c3043907363d58c3e8393066c0c180212536530ca7b90308337066c76381c9006607060469182833b14e4a53419b830607240cd819d08fe070476a8cd3199e) (ReplayFast.packedGroup 6 0x9c02694c302be03a4104d67d26220816c3683a682bf011c0a380f100fe01a492084b10a0a074c0ae9310809b011c21382cb009a0204070d7110d9d0136026804708fe61bc07483530b6a51fc45c9279242a225c07085ed08fa10a4259844102be059e0a9816682bf12ec0af85c282cf5c6416b804b0171038623f804705960134c3780e928fe230442488b722a622e441b92790b6a106c7b08d371a760384092813b02a63cfc72e852d073a5b44b7583d12c4a57ac2af872b096e12d47d0815d0eb63ea42e381671f4e154c9f44167916e454c33d87ab0b3a138421e86070c650386026804705963d8469d8d3708fe61bc074947f1182212445c92790b6a00cc070845d02ce3974b6d82d72e32010402580b9023a0fa20b3cf61025a57ac0ae94a11e7e14b4b75855f1f421d6c7d4926d0b8e1abc5e440e188fe51fc4608849117e21642da959900e23974116812d07be57acadf8287035602f4102820916fe0382026c047059611fc01394c3009a0204b88816701d216d4a3f8d6f117249e490a824b240645fc778812508b2117c98484e70bc60eb423e8fd282cf051c901404d804e0b2c023847f0ab203a4a3f8ae31ade59f445b815d2296454c8a6958b04ba138492e973f004e530c026966b02cd0136acc835301d2009ca61842708fe59ac1d6804d2ba2084c10d8fd31cb6368c83283028ab311fc0a380f100fe01a492084b1096614140e9815d015d12c6078977525f90b2e02393f30276096432388c51ec6518c155c2cb055512969f18d1285c711fc258404788fe157402382e32e52571400094c329ee3a2a171c04705c64a6c74440478aba09ec2ac80e905c611fc2da947f117222dcb56889722a612942f695c508520004a618047087e18342b194f71c41158ea3f88b722962b8ca67967d2c0a05a447a826910a6233a252c0e908fe12922aec55901d20b8c213844908fe02342ae85b528fe2c7c45c88b72d5a49e490a889722a6158c2f695c5164a11f421480012e321ad43f8843f1c261efc3f38b2915c6251c595456388fe03a42ae84a5a8fe5ab470f84a5004e59f474745598ab24f4c2aed29b1ca2386c635986d1d1515660a38d5305c611fc234929b028e387c657849b0bda571445c8003112e60742148e2109664a5413a827701e6155ebbd90ba88d3009c0a394cf077f097428042e385c60efc94d8e1a839b124c0e643bfaf0203a4171847908fe106c2da947f11725ab426e93a104a604941df805f0a5a11a4353940089bb5e040c9446988fe51fc45b91531172225c41b92792d5a16d420d852d27c65b441ce84690abe1cac2f1842d00020014a618047087e50a40868cc30c0e13722a9c62f22b10b8e7b1847908fe009cbc080e92a7259f4a6182e30326094c2a98ffd22c655ba2a9c6a7299a4e6c2f186fb0aa63a1c7fc816124e9154e12481830f250b8e01394c32cfa11e4213847f28fe35bcb5680111c4e38c41d58635092609241808e370a4a0b8a29bc4ed0b391456af897be8a1f08bc0958b928a1b1d84be192808a0f117c93e4503b08e384a280d73f24f913f679b96d31ec913ee7968ee518d63aaa27bc41107662c42279d4f71d3913c623d836e89cf086445b88c1229621248a6825d055a0f540d580d7262e00b401781e703ca46ec67086a289cb11cc1b744bf84ea55b41c580cd24b912f63209506888311fca3f88b9242a49e42da84412e625bd425f444188fe574425e815f88fe51fc45b91531172225c41b92790b6a106c09493e30a5a0e74b6884150abe18ac3168649085a00040028441087e56f4385815f22b11376060915889a715149c743e987d23cfa267c47d178a4cc225fc5e308fa170a0b3cfc52946425a026c02726d60044b4688b722a6562c27085b521a2057492e914b229a0974023860308fe574411f96f504464b2c0268da328423f4a008c027002239b47f094832cfa0574a5190f4802316d4013805d2d1a011c868967d117222dc385815d02ce05a444b914b22a64534ac581f5002238d4a518e90897b5bd425dcf351a3a04ec04c80f724fa006422e934d260d12e6b8882ba89630a6ca3f44a79d2a3e9c801802115c659f40ae94a3226112962da8e1f21a20574a518186875b0eb47d344a38dc6248c8f284bc88fb1d84aa483ee88db12842af86e9306911a693c93f3024a0e7429686270abe1d2c1ad442f88de10ba233d0b51d65118685a8ec288b70914bf444518b5e127495b96ea887311dc217c53906f50d9e23b864106cd056623b815887670ecc3b683e30b8510961758388884703e404c813d246d108623e914c882f13b492e41418102050220ac41b08fe16d424e88b90a4e230442488b7116620dcae881292e420594b5496e12ce9100ea2b96d08283093c0a08068875b009c2da90d12cfa35bc0ae91312946400a196c493065a0eb21fbd4e9028202349ae43f1a672515c97643ef8ec249a21f5d5a707d312ccb6843e78926550c92743d187be5cea008c41b0036527cadc801111a612fa1dbc0d7076d0bb600d82ec877f54e470643b989260db41d643b789665b521dac12d2bc50e9e1d3912a87670f7cc3043b1a82604ba1d6c4932a82459c18043ab825a04a471343a782ba0584a518ffc81c320ac070439d80be42da085c0d72da903a608580e91d990b7e045805b888e016a0c1c4930659))) (q (ReplayFast.packedGroup 6 0x12ee48d88b9112e20dc008847f08364a6cae285ed1c12001421484b3288a164a137c4e10182057493c80e90c16382422380ff16b612ec794826f0b9216743478c7f183e579464087611ded12ee2d384bb18de174c798460b906e11fc20d8cb3000a03d426a88ef0b273b0c1ce86270b2518067828d0b1a1217762e7894c8b2757941158ef7065e04ac89f4587844e03a42c985868bb30044a6194c5004e37ca2c3c587002211fc2ec8567298600040138ea92b52571475045d99dca36ac75545878b0e164e00894c3298a164a2c3cf6d002211fc20d8eab0b0e3a9c48d86290ace22e41ce8ea9242a3a64bd597371d3d089e00882271b523ab22ebc085043249849518da7055916ee0088595a5363a822c4c92703cd089e0748227298a00442c494c30b27007401393191be516269d985cf0022161c6d585891d421194a61800127bd162623a801108fe36ac75094c3000252ac2598d01295a090431d82a70625089e07494c5044d15b639f95c8844f16242c9856d0b0e089c008847f1b5633247508cc51d4e5324a6188b7000200a48a9967729564fa42f185e709664564a228727048218ecb7693708b2703fc0429317003a530a2c4c0111eda37ca113c56d044e161e0088f6d1d39089e23f849b002222dc8a59153126e37cc7508ccb1d4e4cac07f85a7003a0004b4c9217048244dcae484b30bc60cdc11383c90aad15b600885fd0ada37cc6d58df88b03032482f456f8ba603a22b6c47124a915ae33d86090d5e31ec8be8bf88acf246c45b9153117e244423f86090c52530c9f486810b0260ea2aecfbb1c96510483845599b1644ca2a9d13327760574bc18eb68393452c8a981c92265147e092812b246a37d2260c1510981140e067818a89fb0d8458044f782ba4d421c9c0272296454c03c83932265139e13a922c89771d5c27093570b0e12cc3ea87170a3d129e23b944a894b0064017827888d3149c2d392bb2bad110609a808326b91086062828a87d70d0c21043e984165cf21e8c63b2ad208821e6c25d2f210ebe0c18bbe875b124c1bd8641054d0e0e1979016805b29bc19e847324fa08fc32092952ada4b4413a838b005a030c06680d50706027c99b81ea874f16d40744329829a54da158c761045e0442155c44915c90a0601382b084531324bcc420982aa460c23b92f282bf1d2ca994011a56a0042089c4e125fd011e12382208023011c008811302be0824040935b1ef1082608980470022057c70d94c529ee3e720afd06302be0834851847f08e65214074947f117249e42da827b2896049409d8209218a0fac79a420988fe51fc45c8837094a22dc8a9921524f216d420d82091c3e34ec79f94c52a0a41ac296839d2da2181c2af872b0dd21284319420d849e054c2d0415f9c2a5314a7b8f7e8227057c239811300223d7c1068f9b26aa11ccacc8f6b045e246c45f88591c36082ca62828508963e72106c47326aa13720afc1130022011c7bc41138022011c08990a302be11ccacc85c31ec2246c45c9279242a49f40a380e9041316d4267415f808e0044089847326aa428c2399599273a178c0af818f1825057e48d88bb103622dc8a988bf101a216423f80e9028e16840af822d1cba34dc69d8e1f041637bca82828b050a00ec312860d075e0f6c05f86b882273d640f7811308fe3df46928d2130de03a4ae88f6504aa0816acc971905ae117caf095e525a208348b4411383de11fc089818f1efa0234ae897191ec9044e48d88bb103622dc8a988bf10b222e441b847f1efa347c6918e1504165314659950520d600ec7bf80050c1a035c05f82051eca13f412a95990a5a117c112822904ba0cbc14480c50225081648d88bf10b208bca2e41ef8c8e3d8c9f98259118a051c09d82ab0325057e48d88b9242a22fc40688590b424d74116808d0cae063c3b0850304161894145943105090046013801102be4f4c0749311298607ba0afc01102be051c09d80e9040a48bc7e0420582be051c0748011004e36ac10441efacfa08120afc04700224e240139071299e36ac026c25d252a43ba008c047009a004401394c302be246c9888d79297602ac45c815d09c209743019279242a49740f784731742566407485b51ade133c93e813b252a3f4a0f7c25d004e61bc07483532cfa35bc0f796cb0276026492d919301ee2c0c87a8dbb08c611ac18183cd0d4507be94a8fe082bf009ca61847f050211cc5d080e928fe35bc45b914b229a097493e813b252a400a008c0272986013423f815f04f64f4c12580e906a616d4a3f967d1ade22e445b9279242a454cac584e1002211cc9ce85a12b3204ec0f784cf218a396c6a28fd32b4e060ca0f41ef88e6129c7ff8d5903064cdc2a081ee80234f4c07480271ade530ca7b801082bf0134013804708fe11a4074808d0b6a51fc5718d6f116e22ec8a9881b2c164b540ae808d2e32009c074967d0892057c27b8b1f164a0ca43fb8b11164e065c30f803a859709740a385008503009ca61986d21ed057e73494a31c510136013804708fe11e4a61804d27e646340a3813b05020234a3f967d1ade22dc0af93b70021057e31a86a72806572c2498fdc809b11e49bf82e301d1011e23f8047009a0b2c0af8f9b1a6234cc48d95c5116e00048a994c3087e3e742708287a52a08fc13b827525960c0c1c5925c82bf) (q (ReplayFast.packedGroup 6 0x9ca6780c1002211fc13380ff0b9e13842f684290966147438b862504fa057e0af811084cf022470284490afa2c7a0fac1c9004e00fc11380e90022173c0fa803312360224a6788bf116e22ec12e88592296206c3208225226608b40ae820b04cd07d607480c1002200fc0e481e9044e37f407f85cf19c63394013847f299e126c12e88bf116e190492f82252bca21648a59153045a3bac899958b2c160574270860325fe3c042a993bb07aa2df475b828b279204e4af892f7040618740098201056a48b478341e9807e00440f481c9004e089c23f849b297602ac45b825d0c06452c32091332f22057479393bb216a3b020f4cda90393004474e81c908fe246c45b91532a0a138445d881b018200fc07485cf00661124105803b01ae43e20e4c1c9018200fc07480111d3a3a846f9891b1172485400880ff0bda5d1ca998e9f0e96164a0e4c1c9002203042ca41c984de03a407f80111d5600fc0e487150225072648d88b722a603a401f801101823aac23f8ea1039210fc21e80010c0659fc2f186372a661e1c32d41c981fe1384089c5cf2a66364426887810f0e0b548fb851c8183030400881f5022600cc044803f044e03a40e496651d664c446bc817102ba138497f8ee28393089c0748011123622dc8a591532266562c0ae84e125fe07245d2957a8393089c074891b116e452c899815d22a6562c27092ff0022072467e85dc8393246c45b91532b16452c899815d00ba11fc20d81c90b06581c270891b1176206c45f880d10b203a410585cf099a099c32581e8822700fc0fa822701d2004498796651bea4c440b8815d1af2044c70241f5807e03a400885cf1996331c4a641e98076189406b9838836300449878df28183231401f80e900224ecc68285dc8153169c2ad403f807e02a42c3801100660224060929b1db90306013822701d20044060891b1bde533c45c88bf1176183412e888110b2206c98882691af103060088da925363c0a01fc0110b0e02a411380e9007e4ee448d8def297622dc301825d01ea1354477864122965e4475e95871e3d00fe0088587015200cc04482270cf606c466b8cdb27723b9448d93112a7a37bc6bc88b91176030412e81f51102206c0f4803f0c82497caf282250c3a0cbc2e1822d00761d84062830b06e106c6013822701d2004423f81b1299e246c6f7825d04be22e445f88b71176220442c914b22a6206c899950504d303040ae870b0c82497caf28225065e08b4105803b0516099c06285d305723374b7e8d0c84cf00ec95c828a8363089c0088641277233fc681820b123635e4a5d88bf116e22ec12e825f10b2452c40d8225226600ec11680c1084102a62c38027044e03a400882f90c8e0c3c0548e031dfe246c98894bb015603fc2f688b904ba180c44b864108525e442598f1f11de05c475e40a980220c3c17c8587004e089c33d80a919ae336c76e891b262235e4a5d80ab0c0e17b445c80c1077609740fa889704d210a442884b7096a497c4668889065e23d41fc862d0ea214bc39b40a9861e0be42c3801108fe126c45b91532c16180c8a5913302ba22e444b8027299e0974323822701d21904af282252f2208b41f580ff0152126c45c92152eee1d8445f885924f2044430e8f0103620a2c1338f0707aa182a054c0111dd6396c2f680a9085258b475a43eb9bfa0b846fd430f85f2191c2c38027044e03a4008843519f233dc701891b262235e4a5d80ab01fe111c45b84e104ba180c8a586412f223c7c0b88ebd061e0fac2ff85f718361b6c9ca8e5728c910d617c8587004e089c074801108fe533c24d825d117222dc8a9958b2c16138430192790c8e1904af297910a3e03fc22384d5086a146c22c85d30d6a1a7228fcdfb1c0a1d8428f826685f3161c00882f91b523b9217cc0110bae161c17c8da91e410be600888c5004e089c074847f093622dc8a59153229a44ccac5960b04ba057427086031b5234147038f0301fe1904af282252f2239741168f2705f249749dd8f2f1d82174c0bb809926a22c0cbdf45d78b0e004411380e908fe126c45b914b22a64534ac5960b04ba138430191371c0e03fc2238641044a016c26a93550a3611642e991cf0d39161e00885d70b2a175c2c380111d4e03a40088e9d1992331448d8cb3041603d426a86011bde22e445f88bb000a23bc74f860d106e216440d8e99045e04ac01d852d05165894062810c8c17174c09281d48c031354a3845d78b0e089c0088ea70c023a747508ccb198e37cc48d85ed1172485444b97770852190474f84b30bad18062c3822700223a746658cc71be6246c45c92150c82135491085e32eee3a7c2ebd6f505ae615c19c95df2e01164e11786568b0f004475588c50b0e00449dc85948b0f09bc11380110977332c14fc241053d09be0088df284c314b4bb64227844e00442c38f2d01d209840088ead0022246c45c88971a16342411a826f0bae3c148ba8e0884df009ca67825d264a117c0088d0b1a0e342410e826f09864dd4704426f804e533c12e827b264a08740f4845f09864fea130c0110b0e246c45b915301d23ab4988958b02ba13841308f230022173c300929b1c1203fca99814b09a2147414e91f284c300442c38ee71d5a009c1138f2d299e098412f825d123622dc8a9958b26221abc45f88e3117203a425d826f1e09) (ReplayFast.packedGroup 6 0x80c30f83e5238649c21f2cc170506319cc228c68879b198431a82248777447482491230b56321a03ac4790cc201b403f9225024a1a9456986350012124c1c2818306021504aec8d511bae35a46f3955f0b6e0f9412e807487731a9434883b9236e091c96743b9877211e43d983850d22091c23c8635244a19dc5e592ce877311e4330806d00fe1a9456982e9860e1d0438895d90bf6150425484ad0f72175417491f72df214621d9d1b72b910dc69dc80091dc23bf418a8e010416006c9e8953e862b00246788cf5053d064e0c99403032600241b84193862a5e040c980091a5a34ac14f4371849a0dc21cbc473273a01c40ef81e316f62de421980b9301e145c5c2439180ce0eccbac900c86e31a9c31a8ea528c611e49e992251f1e3ddc6958e19273230347a59539024a006c2fd85f507723cec7c8852d0b56237218ac0091d490c3e17b91bb23d50be60a580f508de136c26485cf2ac64c541c8853485db03d430042e38136006215cc4af09dd0ad6a7b8e6c853703d4b69427d813e0062137d307023909a616b81490161099e26895330b9e147414e81d48493111c26a8fd0844f178c0fad1372b9209049fb81e683d31344bdd41b180b603e4300808a81ab135407c80b881570054ab6403f8c6a11d418a80ba8053452cae5913308c613da008d6ed1cb900260048f6d0051002601480ab001200fc008931102ba05842304029802202ac756802900124c3c2ec40c38ee2509a014c01100523aa40558ead0ace035400880ab1d5a3a8406185bb266637ca06ac01101563ab47508eab018650ec00440c38bc659ca014c0110af202ac004854b08fe3a8475694c9298622dc014915327d20004b3f94ab0bde508a055c0ab004e002401f801101864c44b3e815d02c242d475f40c38156002429c84930b821e62055d4f70186002401f801101563aac74e8ea92cc222fc42c80d503d23a7c1f481b083d300440558ea9007e16bc0c7808b001207a474c818502ca2b5456d85132e8d07a60048d1701ab00440558ea9007e3a746658009031e0d4c23f85951be600ac74f944108a23a62055c493001214e41bd891b117e216400880c3001211bc755845f007e063c1a9847f19963a7475085952b8a37cc000802b01563a7c30183cd0885030e6d4800908ea00fc0c78353002211fc0619403049a4e64606927b0bc617ec2fa877519963a8475795d925ca5e1c2dc88b9116e485c44b9153000210a421f84b32b19030e01f818f0012004417a80bb08fe126c46088491d5216bc74e808b1d3206140b296eb15b62b5474f82272f26112205dc53f027e42d4050d34d0a05002601f801108fe002401380c3014259f4a618f291e463cb46b785b528fe2b8c76188b902ba02ac6bc854524f2183405d827b2fc23bdc2b19330817700fc05080c30022002401394c31e5a533c12e847f1e4651fc45c921524f235bc76185b51dce4cecb6c8ef68143030c0048027002202ec05040c3a9ee00240138011018600fc06a80ab0c06533c12e967d0c7e3c7a06ad4f7007e002423f947f116e454cb0586032296453412e80270022030cb3e80d50c7e3b8a06ac009007e11fca3f88b722a6452c8a6825d2c1622e490a9279004e16d46b78011018659f41cb8f271d7e4cec32095071cb5030e0048027007e004405d967d1e3e0924792829b2f0d02ee00482e3007d00ae16b8641047a615c53795e52bc20ce4ab6838b260e191406180cd01a9002601f801108fe106c0048cc91d4e16d4b4694c5117222dcb568ead22a63a84adb9505277213543038eab00563a64b4f8e9f2ba213ca015c83724f20e74316802a8143530c791402b82525b4429693e308d900260088df3005615e401f818f06a6004423f841b19963a9ca3f88b9117e22dc93c92151222454c05d8ead0c12530c9f4801d00020024014801903d23aacc2a981d057a09747508e992db2028474f821d2ba23a720f4ccc519924d7c89b8ea104ba59fca5585e730061a0a05dc5b51996063c1a980bb0c8253dc7558e9d26763a7c53784bf2bc9045e3ae85eb0ca100ae0088ea9007e598401580111172045c7539279007e16bc008852707de3a7ca7b86412a0e3a7420a8e98822f0044015803f1d5602ee0c78353097637ca015c03f0b5e127c008802b0ace3ab2015c02b117e2444008847f1d5a18247558eaf0f3a1a1a015c8b90022106c0158ead0c12530c7558df31d4e0004004824d0d564d7ca8e9831168e61043139683017501662f784b7085100ae00887bf007e063c23f81f500b213ec12091372b923ab412e97950c12530c0f4801d0056099c00c811715be2f845f98be9009e1fc43fe87f70a0a2f745fb8be717ea2fbc37482831251099e04784491645016600882271c0e3cb422382270d5e1824a61801d0ad631ec101960100b214249104227a75614149d241f5802200fc2d7818f09f644dcbca8ead0c12022c59c41e9916e454c45f89110c125d7a091c24d0d4e18d4091808504321b0c3669541292e5ea43c9968483932c340e28c4c8183111c97c403f807e53dc113403f844e03a4008803f039203042e781e91dc6124c29c879883d3030401f81c90022009c48d88b7229644cc9dd815d08cd03060e481f505da03a401f85cf044e07240f481f5123622dc8a5913302ba454cac584e125fe22fc40688b9112e)))) (q (q (ReplayFast.packedGroup 6 0x165683d85ad20fd0dfe07f8520864b11d431a95c9226e09dc34993c906010ba619294f7007e18d4307918d27e60d6c03f85e30bfa1654174837f08211656186910321be44447c6903f242e0004b3e42e98c1e0c948c6807f061a18d41ad825908f253343228c7905d216520f9d5c903e60792307c03f19da0a7c19245dd895e13ba254c63508b2197c61f43258c6a0c94a7b96af0c7a17ec2fa83252766112423a94f7007e191c044834f0e224b941838b24869f022425491c31afa005a192c325079a1122192c3b30bba0d3c31a832506b600fc254c5bb1e250c7618e860c869f0d3c224850b27490d3e8e18635064a0d6ca7b803f0bba12a48db860f04ae47841a78eec895317749d5832529ee18646be86c70952095c8c38db30c2a2c84155861d164512a631a968f095118662ee91c30c8e005e5948b0116562c4439487c5002d183e8e1860f03da1b14a6987b88bbb53dc31a832506b60222254d1c30c1e07b4390860c864b53dc2ee918d27e60c940e1808c864b1774322847904b2533401f85e30bfa193c19284490c321c44183874109525762322d5cd0ba91866098865318b6314a2eec03f0bc617f432783250892192c32f85dd0c3216ec6a083068b7716ec59446198bba0c942fe844929ee191c32a91b70c32063c32246558bba00fc2f185fd0c9e0c94071465398ea31cc3e08c708c9f440c8858e7b21be31b4888464ba9ee19262fe863f889213f60448b24864b470c735927129ee0c9433085fb23ee0c146be91c30bfa112401f8647011213f45948b11160219141a383a10dd6063c8db889116550c9631a832508f2096433a43258bf635f48e185fd089200fc192825709fb02245948b1109fa3bb2192c5fb1afa470c01f86352d0a30fc8db83250c7d19162ea830d163d18fe1d08eec89df03342774325a38635f4192463d88ea066230cc08916122c4459492cd164d18468e18582861b0c343088619302e410a319c2292ffe3d2a312c6251ef640b40b08fdc8c4b08a47a381651e6d0a0e62b8c2305062ff22a1c5410a85105619184148ac71ec42b14381870257221bfc37f2b910c3618698332091187e4418b3d16821f4c5a846198b6216a4820461396522c7c3e88b108c2316e4a1c85ad2095183e8e1872503d91836a6986bf043e44ec0fb86a28c172cb42d797148c0f45942c146018da64dc2052c0a503c90bc6a69832305e117e6334949289e72c5c5a487c916990d468d980e286930d4427941c98392315c1a48c408bdf07ccae445e7848219c22eed4f70111038e58e80e3297e2c622ecc1d33092076a2ebcaeb15da2ba22ddcb270f822caa2cbc4d7017116566158c5b192a1f1462c459381324efc090435d843e07dc89b435186ba0d44ac7435d95fa0d745834587a00e2b9a1b0d6552c92165cb50434f95fe2c141a7836115f90f4e18a806685e31afc178821e879f0f4c1e7869e8b0709040f542f1a2760bc22b3c5671e490c5618a8f148aeb1eac2e588068ae70714637456b992632443e48c568acf04ac76243258ace302c1928c3d06a231222b3c3d51872302a2b1d7412bb10c36896830c8ab7007c247953f243a01e22a9c01b203d14662da96b4895b54247eb44a9895a12a428c40a98152575a297c01f2cf9147e12985028a2f11e491290bf00d914268c085a1026a0232281c13b244913ee2da9738832f065c06244f787a6532a279caef15e20d2457944bf8eb604bc1f1815d30560dd225dc1710b4e522a236c12902c2123c2d596eb08cf2114421883722965482230c1271265116e4608849116e05ac2d78933034e3f241ef8fba88a35fb4181443d9b9235bc6a64435a0fa35bc7de438384ba0e0a15fd1bb0d35039e16b814901ce54ea054c8b924f202a20bac09901ee074c0bb8175057d105e0bd841684fb4c1c13e44218256243220ac2572d25011e23c8247008e04d4037404788f2011a01fd3e5007d0fe6820940b222d0f962d896c480eb122c01383e4807f00fc774807486fb09649a3962908f218d4949822126e21a4c36986c50da20df2146c241261619c201fc3f900ea00241468ecf1e2e33c467a863508ea00fc210878d08b6055c2fa85fb25ca15cc2ba808b0a0a1052210c0091e2e0a3401f8ebb0a623b3c0b2840530be043c41c88252ade3a9218ac12b1d750a36146807485834a3ca8895f8851b0c54160422982d60a32089c0ff02965dc41148112882b061456a816502d63cea1fcc2f500e90fae2db874f0abd0b062e784751b22052c07a83eb09a20b04ab18449262a17e421d43eb8b9e54cc6c880f509a21e04c3a437182fa245a0c9c171054101d6a7b819300ea13741b84075801201d46c48049053d0f960b082a080eb01d41e6c4710c6a17f49d28fb52b92090433986770e7e1a9491f43b99aae02347304075832609ec1b8807507710eee09a82208773096423c94cd27e618d494a92d104ee53e45e5436da52a0974a98407584b246349f9847904f618d403a808d1aae04d494a8693054e0c0203ac19304f601d47b192950d4a11e431a825d0d260ee41b6835a877300248a6882710462164452960b04b211e4912806d0cee01fc902879307221bcc144861f0c3a317a03ac3b90d4a11e4004866123964894036812500fe01d42ea83cd04ba4534413882310b22294b058f6300ce48141c883bb0512) (q (ReplayFast.packedGroup 6 0x93435380e30c8e00fc5da80570c6a1124051939f02625a7414797b881471a9c0718647007e2ed402b81af2996028c053c11b051e1a6a051c6a70c8e00fc5da805701c61124126829d0b5a014cc0981ff04e216040f298050146029c29140e381c60bd41084283ac5609f20ccc85f0d8e1b443c94131881207b2071c13101c618d40898647007e2ed402b819903931e341924199807e191c5da805701c609f4098803f0c8e2ed402b93f301c609641cd81ea82634ee4071821108ea4e64323803f176a015c3c68131050619947898eed0c7e066476f83e1162e173c04541999e2607748f681990116187c8db8368833347b478981dd033216541f08b170082013c00c85dd06fd066678991ed0ad606648db81c8850700fc071821108ea191c5da80570f1a18d419286728423191c01f8bb500ae038c108827dab921a342c142118c8e00fc5da80570422038c2c142118c6a53620ccc56b167613dc02581d48263038c9e5411388f245aa071c647007e2ed402b86350bea17ec32e8669065a191c01f8bb500ae1974a7b8131022647b40cc82af231a4fcc020804f0096006407185dd0ad214820ccc1130236191c01f8bb500ae04c432e93b1042206643ba8ced034257248db83c90d350846323803f176a015c32e813102261ddc9d88ced0342046c33583b30d360f241cf41a184fa5762089c647007e2ed402b865d29ee19ac2fd867902260a0c10881a105f60df432e82af87660aba0d0c03f0c8e2ed402b85fb0cd61974a7b8679022619a4141821129960684157c08b09e63c4a108c7930baa0c3439c856b04210a0e32e878d0baa0c347b1821f81162cea108c2830ed90686b1482208227191c01f8bb500ae04c463e8113033317ec0c1c56d0f2504c6323803f176a015c32e866929ee19ac2fe85e30c6a04c48f694d30d7e046ca65869b03ee087c01882ef2b92006439f82c526e20f441dc864f011213ca098c5fd0892191c01f8bb500ae1974a7b8131011a2c92098c647007e2ed402b866b29ee19e42fe865d0bc60ecc22484fd231a4fccae6814f0262193c2b987cb18a1038e2ea830d18dd015e31a805709260abc31a80e30332038c108818300ad038e18782bf08ba084407180570bce199c0d083190822105420983c5066a13e448b431988ba124c2e4925106e2079cc3b83188343015c24980e3061e179c33382bf0c6a0c7420881e703424e1a18ec30f0422015c2f38667080e079a18cc59b2e010c3e10880e300ae17ec254866d1afa1c443d987b12bb209f4a7b81e504fa0c6c1e5930708264d9400c81cf095612bc28e42bf8d4e093433842118422303402b80e3092600fc31a82bf06b619dc04482570822172418783192772112218ccb29163e2c9c3e68f12861f36cc6be91e1064e1b1cbb28d3e857f015c2fa85fd0bf6112415f831d09f90846071805709260c3c19182110d4e0d72108c63505e20934147821127b219c2187c4710892038c18786a7057e199c2f781ec861f0c3c2f340e380ae124c31a80e3055f1a943d58c3f0bcd038e15783c301c6013c01f8635069e0d6c1c28f130c220d42071c635069e038c0cc421b84364c1c18c40e3870a0abc1e18213043600fc31a834f06b61a9c02b840701163c4c21e80e30e221ecca069307281d10f61a78610880f117424980ff0b9249441b885c509da5c021e1c34f27950e162f3834f855e015c187865f03070d3c1c285fb0bea124c01f8635231a0bd4180818300fe15042a18d271b8e10f46b2434f80ae124c01f8635060233b42a1431d8c6a11e4196430f80ae124c31a95410ac630fa183c2eb00a50ba60749034855f0abc22482d1a7660f32157c635055e0b4435382bf06b60224174824115e90ba602b8b2916221a9c249803f0c6a191c17480170d222bec13f8ede85d3470c18e8b270d221f3c57d827f0ed90afe3538057092618d432f82bf231a4fcc180808d038a06b4bbc8542857f197c2fd85f50d4e015c01f8647057d0b4631a82e906b60b42174c2af03be533423c94f709f90abe9d58057092600fc31a82af06b60b44353808905562c4459482e90cce3c4c18086130f8a163c59542e9964207b48e18621164d0b46338824d09f90afe1a7836b060d0abe02b84930c6a0abc32f82bf05f6150c18042bf80ae0abc32f83850cc20eb432f86a70bf617d402b803f0c8e0ee41a787b106d60d8a157c5fb0bea015c31a82af0cda0cb2157c679299a11e427e82af04e2014a04fc321013d06be17b83c707860afa04fc0ff2831015e12082e90d4a18d433895652d0a12a4aa0830f0f4e5764a7b864504fa027c02b81af09521e9caec84070c39015e17486a50ce2559431a96852a820c3c25487a72bb2191413e96bb05a2015c5d78653101213e49ea465384fa0c7e31e81e485a30ba435286712aca18d4b429541061e12a43d395d90c8a09f40f2863d274d027e17486a50ce2559431a96852a820c3c25487a72bb2191404f827d843609f4b8040578c8a53dc17486a50c6a5a14aa086712aca0c3c23c808b00ae0c7c983409f8c8a0ba435286352d0a5504338956509521e9caec830f03ca0b449838019013e0c0c13a91368c8b53dc17486a50c6a584c224956508f213f231ec3210c3b026c30cd3070031183ea068723283116b6224808716490ba617484750c1e586c12c83252999) (ReplayFast.packedGroup 6 0x462462291751cfe03e487e8b632b16016405f9500858b0954af68e531cfd0afe84490e31f22447c89082b99ca639fc6ed8dd900550ade248944e8567002478641bf8b7205846a181be855f03a482142ab82d64a5ca0983e4854f5424319429f88ba524a141c0091c9909f6004906c802f5e0413e87bf19e2005a13ec7bf0c8e231400b41ed892205c4a8b88eb00f9031605e80c4826315ac09887d30f96329a098c56b18ca1f1c6304017826200fc00b95c9048244dc39f83c9124e09e417e82ff05d609f4a2181ed058a0e2213ed5c90e7e0a0cb7a91d8826f04dcc04421388322f0a098c01702621e3423a803f0c7652f424a83008263093400b81312b921cfc8b291d903d504c600b95c92bb644dc136863b009e028c07a8f72802f005c23a863b048219d200bc017026246340e193f2826304c400b82131b6600fcb3c9136842700fc00b974b049a19c42fe85fb2c0235f4109803f049a19c4b00827d053a440c6d29128853b0024789427d807e093433896010bfa09f410c970b0bad09f622485ba84270a9404284493025005e1098241002e00fc13e9137051f17c4493427d807e09f49d1951484fb04c400b827d051e00fc3389601194a1134ae49137079209e417e82ff05d600bc1c4811d014a159c5ea40178ce217f401f86472bba112414e82b705660784b1d8016853b19c42fe95dd08920a3c01f960130260a4489b428f98f219c2109c47904b259ba098c03f042631f40989136851b025c134421384ae355cb5e827d0ce200fc63e81e104260e849fa913684fb192433842718a961462124c52b07d501d60948074846f14b4236421d8c760a32108c241044107b623a83d083930dbc1d641af89121e2a023ccd1008d068607c8248818714f4061419988d60a9a0c1c081059901ae223806a82630a3c2c841238bea18da089c05d114d038e01f97908197120cb6f40a7807e4f6a051c2372969026e02e8bba80af37a410e404f819e0632025c09b1dd900fe168803f01461a943238bb500ae1e0ca7b804b0c6a044c31f81232795012e0518647007e2ed402b804b29ee1dbc3c186a5035e013c0538647176a0c8c0d0840b276233b2053c03f0c8e2ed402b80a30d4a1e0ca7b804b009e06bc05393b108160c6c93840a7807e191c5da805701461a943c194f7009e33b414f404f8cd219ac053804e8097191c01f8bb500ae028c35287830096032c07181238c6a090489b930b273e09dc00a95412e01046e28d95df057202d2071c0a30d4a53dc31a804b02264ee431f40d3a9a61afc3ed832b243e44ec0fb869a8197012c9e5409b82563ae2025d4f70c8e00fc5da805701461dbc3c187810d4a1d2c31a866b0cd20734025918d27e6049404d80d3014e010408d40a7a7e6029c8c6409b80964fcc092918d0c6a028c35281cd0c8e00fc5da805729ee1dbc3c187810e96038c065809b0086034c08dc2e32bb1034e6e38dcd08d23722065c647007e2ed402b80a30ede1c3caec80d301461a94323803f176a015c3ed876f0e1e576433580cb0e1e183c31e95e081c74fcc8c686690cd6029e1dd808c8097029c08d81e101461a94323803f176a015c33594f70ede1e0c6768eed0096013c0d087ad100e1a6c1e4834906ae0714045404f8bfa02240f6404b8ede576408d81e10c6a1a940e6866b0fda1f6c34d81f7243e06841e483490096010402780190bba12ac28d40a781461a94323803f176a015c3b7878319da576405380d301c617e434b913681c7191c01f8bb500ae028c3b786350d4a33b4aec8c3f100e118c27c850527a9034e35286350fb6142c27f8c3f08c64f52053c03f0c8e2ed402b80a30d4a1dbc04d803f0c8e2ed402b80a30d4a1dbc67695d9014e1f6c065866b0c8e2ed418f40cb85ee46ec13b869a814f028c352864a8147191c01f8bb500ae038c14e80a308f246349f98395038648141f6940328c64e641528449035e0c1c20740a3814617f498980a680a336cc2088323019601442ec40a7879a028e05182f50146029c323803f176a072402b40a7814611d405386352769029e323803f176a015c05180e30f1a19ac32e81af014e103418d832303c9029e323803f176a015c051877501c62b2c32e829d014e034c0f4821081a7191c5da8449013730cc02998132bb2026c06440a381c6191c01f8bb500ae028c24980d30262048c138821303060664c2191e91206181a138c123279504c601f80d30146124c3238bb500ae038c14e8635089202245938123164218845728323230e1afca6982f10c1a1e243bb913b0cc60d8c2f0836a824718d42fa85fb0cba09c2069c0a30926038c323803f176a015c31a86a7049a5a740698219024604c2069c6a70146191c01f8bb500ae038c14e844904fa034c1528b2484fb18d42fa85fb04e319a419640a38c8e00fc5da8057014609f401f8647176a015c07180a303330e3c2c141838646060c12b98432fa20f1c0cc869a830718d42c1939f071e5a7420640a3807e191c5da805701c6028c138865d035e33b40c1832303421ddc20641838c8e00fc5da80570bf631f40c14271853a11240448b2703da2c8431082ab0702461a0f6c4490cba2c92051c0e30c8e00fc5da80570c6a1a9c12680a30432048c108939f03da5a748b842118432093435380e30c8e00fc5da8057035e04c68b881e48147))) (q (ReplayFast.packedGroup 6 0x52cc0d990e6837b0d1c1178761184a06f461341b38c8257bc11f93630366309a15fc419042a426a066c029019a3e3c87d8027057e41041fc882710b20b340338dd51bae36ac015911a859b3e3c6d584430896446a066c02901a600b40668f83059a0ba4180834f00cd0d5e410807a869f09546e38dc504090cd622f93f8859b01fcaf780670ec20a9e2f68b43169606f6950917a819b00b401480d3059a03340de80671e96542415381851e760a1e094815316e106f67a585ab0a4e08bc3b083ef025a0f7cb6488df02ba18cc4428375065e5b2a066c4870a4e106402e8027061e033403386d5050e16ac0b581bd2816138441088251156239c313858d0d4201d4a848a6f252606147fa8d5124ba55b2143d0471ad200aa066c4190a4e0c3c18090471ad2359c94a823f050e4b2c066956c859b00a415fc07f2bde0b340334029857e00a4016808900123c4c6ff8f0b1d46169c00f967d0ade2cea15fc02901a60afc183c0091df50afe014802d083200247858ea30b4e149caeb805d1b3622e4788921500123c2c2f683072eee3bb2014c02d066a0d3c78a85271e123a9467a8cf108320c3c78d80291d9e05acb648356805300a44808ea51e12106478a8527061e3c6c67a8cf1057e08bc1abc02b00cd0c3e10a8936857f03fc67a8f1d19e217b415f830e80533a9478480271e2a149c02e914b218259a49dd8f1b0c4e00a475d434f81a63bf219ac0d30c7d0c7618e811283233aec78a8527091e33d4678811312663c6c01583d28313438473e8e531f1d034e0698919069d034e0c4802d01a60cd41a492c10bee586c72e84d91bba00246e7911525ca4bc407485af093e23040c8884906ad0d760049106866b0d3c0c4802d01a611cc24095991cba419c07483350012441c73b947f025a082c4608397109204ec1abd6eb1fd10d460048b3b0ba644521a7c18901a60d260048f0e866b169c2d7904c865b3b5470392971d55077e79785d3167506260ef89190311077e0c492b503bd0c9e0a785a1045a10cc24d9249063d0c961948e5483bf00b4069818903be304a001c003000e47d20efc329090200240ef822d045e46042d090ad024a07142d3852708d22a5c54a864d2c0d0c8e114818515c10c7eb4493030ae10c76497858528e50c6ebbb8bc50a190626069802d031203a4b3088b7229600240458ea302d659f484d8ae1003a3c446038018863300249878f0a860f33a4676802a85ef4d3428a4189805a034c17b82f90296062217bc0f505da135447780091e16002402584690ec23bb2069c0d305ee246460942f7a0ce034e0698f1885bb11cc11f837b0a1206620efc32908e608fc93e81df2302308c09a81ad17c615f42bf8c2118521774066913905ba00c400c40d385ee419c06941df88e608fc93e81c5230106868c893f881a70bdc0698cf105f1034e17b81a105da0c1c78480671e2a1d84105822f19e23c7418c8f1b01122bdc5a58ae72542077c069885f2e1e2d0a18cd82f24025cda183ce0103431354910844705ee03fc02d82ed0342019c0e2822f0236078c60e42f7860e304c17b430faeee019a183c91905ed0c060b596c885f758a4319818517c50bde01682df011e0bdc2378cf11e3a33d4700820b15ce133426c843b0bee0bec9728af7284e08bcc1b42fb83be10ea17bc4d5011e109c7678f150b562cc45928b3b09f2144c2888b35157e2d2425084a32c950bd61a1859285d723648a44119845a08bc9a38066805b00b408c800920fd0b8e11f8a008233046401682e305e90466016800902320bd4886807f2bde396c166c22f047e2bda15fc033068e08f4b188401185a2d5c60a8275071646c45f14119805a002488682f5005a0bdc08c902d05733d3cc2d825d04c64a5482a411985ea0bdc016800905720afc166961b1cb60f7c17585ed1b963e1c861811904ba4a5488742eb847e58a40c2862517c50afe2da90eb1f32616c12e8263252a0baa15cc00905720b3415f85cd22210bde01680e9005a0bd448c82fb08e60bda17dc5b5001239d4882961b1cb600d48ff83e885ef002473a849f117e21641f495991cb50bd6159802c85d741542da912a85c7002417182ea85df08bc72d42eb9cea3e1c660910e85c7002473a8f8705a3007c86442cd845a08bc9a38e5a858b098cbbf42bf847e308a15cc0e924760024882910d1f0e574472d8d6f2a123f9a0cac5cd2ad500b601692b51e2d00b6844911f222e00b40ca90e308323e4402e84911e2e0ae472d97372e9a240429296ab229652840ae94728573447c87190891f223c5c24884190c520b1482195091fe205841ce882128e5065615c82bf1e2e11cc166873b03290afec238f168573445c844911f1e2e611c72d8761045e08fc61342159052026a016d11f222e422489082bf0e9600b487185ed1f22085472d9777120a46248ba8e7f1cb65ddc4829189120e226478b82b92086051c03f80692de212c215cc22f07be04b44508374842b447c15c90e2805b0afc890802d1bb6376410a8f16859b1e5c8cd85ff0875085623992a10c824b4411f8a6d0e7e1b2410a402d805a0ca478b42bfa2420afc89182cd222e422488f8e5b045e1d84613823f1e2d0b3664c802d9e2e304c6ed8dd900590afe88b90891f220b3415f8066859b447c87185ed0ec208bcbbb8c27193e240448281e322a6) (q (ReplayFast.packedGroup 6 0xc016804d033e01840d581cf011a3d44b3088b72296460c19641cf833e06ac001936f1d5506ae0308003005a06ac1428061035602340cf8003039e00b20d5c04d033e0184001936f0aa6381a030c19f009a00b4001806103563d442d78481093623044248eab08ee586c72e96eb2dc63cfa0d5c0731d5501860168003009a067c10f8009222a06ac2e6847700c249f20e7ced502d62b840e78184843f01cc1a44061828608a40c2828917e201842d78d71043d02fe2d780be85cf383c0b28e0c850b023414242b184c6616a0cfc19f256a000a144c073050b51ac191421f80e658a40c2822917c5067e0268009033e3c4a0dec02b1e21067e026819f000600b40d5c5cd043e16bc074419f800606f40cf81ab1d5d09fe0048ea2837b01340de827f033e382c660801f1e6230bca67427f837a022400197b704cf17440a5953309a203d48ce87ef0a3a074c1fd9648837b000cbc9819f809a00b40018009033e08bc776419f8902057a026c003005a067c7c981bd208a3c641338ff30382586c0268067024e54bc04881552811099e0838f18828b14fc0a281df216906f60cf800326de3c620d5c7851931067e00181ab037a02340cf91831d49067e0d581bd011a000c8c181bd033d077e9a6967b2da5073e29f813f014106f60168003035606f20c5d193269a5c140c541bd837a046608c936d0286061431992bf05f506f604581bd027e06143198ae0837b5e4c0459441030a18cc2028ac0835700a400181ab26de3a920d5d36f033f394c7004029800601cc78e80030ba200b40148b3b0ba203fc0a5979328825dc4a9984d11792019c2ee87711896099c1a28c57069a3132014c0ff0066063c2a585bf11e220bc2e8818f2ee254cc26880dd0bba14745af87db0af62d92001c0d3000600a4057410b89665d42057d0e50012436a014c003005201661ae91188053000c01680290902169c02c80af011a067c70f8f51093222e44608eab112e2124adc84b32e32397409683df2dd606ac0858f3e833f169c0cf816b29162c9459d81870a261414b6a8e06833f154c72140af8052000c05780d180123e22057c059005a00a400180e902d600242408d6f015e3c3c1738fe8817f0344ae74059805a00a42d384810006067c0de80591c3e3ea424c88b91176225c40d85d32b7212cc0a380f52daa5d4479f8e5d02562f2202cc0590b4e3a5c00d84bb26b2568421583b7200901662e985a70902154c004818f093631bc45c889700b203d45b080dd105620cc8d1892d0cfe324428584ff1916323425a80bf09d106f601680890b4e077a0cfc02d0052000c0cf85a700fe0d420cfc02900060d22014c003005a3e4c2478029208a16ac0b58f19009a01ec41288472bd63974b8c808d02a643fc16b80f92da602c47f9809102520a02066d4372da900a601680031f2600a4c378e81009a06f47c9404d8896098c89240299e32000e069802d005203340cf8003009a40acb3088b7229612047bc909b02d643bc225807a809b3de411f81cf1cce007ca9e928d0099073e03f95ed15ee08bc8504003833e03340698029005a000c004848101d23dd401cd5d11ade12b484e4003805a03340cf8029056200b4069823f2bae22ec40d88b72296169c0018007001a25cc5008a97039e294c13f957124ee3852001d5d71176206c45b8527069e38547c0820b00760a147bf86293076000c01c428581ae575c45f8859252a09dc12e8285051208bc1ea8f65029a542402796a2869f08fcaeb88b72296149c7d68627044a0974aa59571003a007c00c80991c510b2e280825d2a790ac603f8973056106ce7f08261214d067e066802d0052067c0d982ca8673112c88442cb80123e1424095c530b6000412e82632cfa4a5482741b3833e033401680290366120416597291c350b2e165985a85e3006cb4d97332bf906ce004807f2bde08fc57b822f2159067e0d980cd005a1064014819f011a0ac64b891f5047e4d8c57b81250c9a11a20cfc0cd036600a40698b91005a1204aeb88b9112e067c158834f029a585422f950925a20ce4027814d0a020cf4b0a845f08b2095407a96db05ae4fe417880b903aa0e8c2e9957e869f45d4709419f8832575c45b8527033d0b3612e985a843703fc9bf81471ad6116422f8069096249042828175254a486c1e7821b26c906ce066802d0052034c0d982cc85c71204a54419fb0b6067c7d642cd86a603a424095d100120b3412a82e31a520812171d5d7116e452c29384191f5a05ac31398672a9d0b36004848129523d9a0d9c07f0b4e2cecaf785d330b20a9a0c4c7951695033601680d3005203340c48f7721c2149c732820b047e017486a844930523074873822f252a1904033825d25a254242ad832f1fb200145a94189819a034c0c480cd005200b40d9808d059a3d2c9b181530276019c31996c8859b03340d9808d005a00a47298e3d06025c6403341b3819a06cc70c915d1f050a1e20c8215842a4d4a0dec01f0036123c0de41b3805a00a406680d31722149c72981b31d0906f603c855b24ca20820d9c5d3047e017465e8e71004e17b485c81bd1d06019c616814d0802542413b8275009e5e2a066c02901a600b406690e103663ddc870902902d60c0403395091fb2061414341b39eee01fc293848f00ba57bc033822f05c657bc0338761045e) (ReplayFast.packedGroup 6 0xc54020cbbd17b100be01180ff2fee02643df91c30032010c017804100a5008e02380230096172403f80ff028e4a9403481db02fa5bfc058801327024984af7805080d700247c240478046062c0254023808e0a7402380091dbe012c02380230c8e2314035844708e210dc2f9960d0b9603fcaac93950f521dbc3ff88050e4613d41fd93070b3a06e4c2e41758be24292035c0470096008c8ca80091df600fc7888ea317524914946800102ea59fa011c0230052011a011c02305da01aa063c3fd07ea0c0a035c047053a011c011806b00120654785406b808e00247878023009605240238009232a3ae477d81c100be14b420c96dd1e21008e023829d0046011c004804b018e56a47854023808e031c02580231bba00242e580f1088e4d5420b83551b9e116422e87230f5e3152011c0470012031c0258eed001208bc3b0806b19ce3a8c0118f10818f067c063804b0b9615e4078818f00662afc1c38b3a833f011c0cf81c380123bb20cfc0470692011c06387610a9600241538efa818f011c00480c71dd9057e24d88b9112e17b408884290e96087a063c0470692011c00480c70c4600d477d815f1e15031e2a5847b008e002402580c7033e3bb2063c417018d067e0048623006a002478780090ec20b846d68f7500464372063c5cb232a124c1f381c3018e0ebc5d184e68317172c03f80f1028e076c200819e808f062c03f80470316012c1158073223a449c03f9195028e3fdcaf780670f2a61640958acc8457062c03f95ef0316012c0cfc0ff0b9601fc9528cfb11fa465420b8147033e05f422c845f24a2076c8658069245a4d940fb822b0aca4faca79894b0ffd062e770818b04cf3a94784803f1b563c6a10dc41b1d4a465410d8eba848b46541e9421f8966431a0c5cee103163c647528f091e3608761319328843714b418741cd88360c3a0c5c18b00963c7432084930f564cd469c96a104ee3c54449819d187607320fcc48b072507360bd85c907ce124c1b0922d0e4615d20e0c6410b920f9c24987ab1a72100434c96a123e615d430a817b0e461b64ab6418b8a96062a035c5c901fe111c9aa84d506aa00f422f81c100d607348fb41c383860eba0c5c04b082e17241f3849301fe19040c5844726aa13541aa845d18860dc40e083032ada50640fc869c83830c8419588708317012c2e483e7031606360a48ba30055062e025847b092619048ca84170b920f9c06382751e3a1eac1d78699245a1b6430a40c78c82031c92f413f85b6165a025c003009601fc023411980124422085c0091e21012e001935f00960a7408c404b8006046402587830ba6100401f880527461e0c2008149027d012e183959f0832174c01f837701fe063c01980091e1a33b47858f1119d6339c2d385270216012c5b08a952c0e3ec406e862f0c6212dc25a88fe823304640014177915220a4aa641758bc6087208cc03f023104fe12283a482333a947708f1b1b563c22085cd5b0266174c07f81751ab6174c07f817701325fdc01f8495021606e43de83210c31042e6ad813323265e7c14f402d827e062a001c003005a02a6845804d80124202016c04d023202a4016930f038100b6001810b001241f40168003009a02a408580091eb603a46c08d85004a170ca848434821702a40268003005a40340859086823300b4001804d015204640c692b5210d073ea848fba835705aca414025891e16ac29392ed004a235c31493c2823302a408c802d00060636074800920da0b8c7ad402582d6149c976812d11ae23848a588b327862124a05960500f6163431681a7004a53ec1de83dc823302a40268003005a4034085d07b1eba05ac02e84870b56149c8998821104a49e40b988e725da163403386a12a1201d47df40a9809a000c3b6802d0152042c2e981190902002483e84cd2cbe0c9cb44411982162e84141847300123d6caeb88b72296561c7de813524f902a60c6802d0006013408580a9023241c47258f59029e0b2a08cc10b02321204b944119a6de3942054c02d00061db4026818d021602a408c8e4b2bae22dc8a58f591be25424c2941198216106420085a70a4e174c24095d7116e3ebc0a68e111f5a542412196f501ea0a3431393f902320752054c5c303561d842d385272bae02a445c84b324f209842af8fbb024a48c20d5c5c30ec2169c24095d7015222e4259927904c23ebcbe98e24831b00b4001876d031a01320cfc07f028e03c49208068831b174c085807f00e600240c6907c8217419c0cf81ab1c9e41bc7ae801f0036073c40b8895021610aa0e7d14b27765d720d5d36f033e41bc7ae85c31c9e007c247801b210e051c0d58817112a235c6ce842b012202647df82610aaa4b1a0d5d14b077e01e20cfd07b00fe3d7402e8073210e149c01390b9211a362410d418d8b4e2cea069c0291dc1023e004907c80c33b1c1718e9c809b000c01480031dc100a60048ede8007034c001804d00524ad4781402980064ad40698003009a00a40c6808f00c106360148089009a034c00197b704ce3c1a014c003031a586c0398477005200b402680d3033e061431281ab2cc249fc46088490b5e116c9558f6483574064117823f17c5067e00196e50319018605d8060831b034c026830700510466aad818c80c306143128ae08053034c0268003005a00a408c8efc809b))))) (q (q (q (ReplayFast.packedGroup 6 0x34a475194c9117249e49d28639036d08ae074801f2cba22dc8a58fce844f00247c48f0f08e635bc9708fe8843f002410f93a91d4633b400f94c9116e452c9d295710c724d1210fd3671e1d086e3ab84688387070c02841df87fe07520e1c1c329ee042a0e1d3670386077c0748d6f040b00240f941df8386077ca4780e883bf03a4004820d03be3d9a0e1c049038608140048feb001200fc7f44205a9d2002407481f3003e0814a9c9112840b11cc01f8e5d1b9e04b47b784b309be132ca2c8317221907ce7c5803f1f11070ea268eb10386077e2da922303bb22e493c9215099d070e004820d1f9501460de830727a6014407441ab8c5214b424195cf1b3622e445b841f083a49e4997855f234a1d740ef4051860e06ac0ee81c30a962ccc02881f31ade3f1c7ef41f39efa3cdc7b284790a5a52e47c086ab0421070e0ee80510b6a120c1278f6302a63df47ef801f056e14b40b081291042119c0d382a124f20f54bf340518b6a573c45c927903860144a4781e380123f5a0f0c2910a01077e3a8942a8387093c2da95cf116e22e493c86290906054c038845f03be619c0e141df9e6e14b4094932f05ae570c2af41dd808e04ec16541c3803e120cab8914b116e51fc07441ab83560ad20d9c527278506ae18393d3035653dc81881c30a8a3dfcc349482835706cc9e981ab007e3df4879852f205d06ce0d994f7035743d481881ab1efd070e8188f7f291e3f820d9d4f7010643d47bf95ef26c258bc2d381b3024a46f47f041c1a78e01e20dec0091cc5033e9068225019e55b4154416782ce57a20d8ccbf040906b60ef97e0831b5cdc131890b10b6110a0bbcb8d00c62bca08dc12d0b56046a0afc3c1078a5a42052c25927e644dc14785f1014a129208dc16b190a426a00bc01705da008a06ac25d0c06038a02dc1772b15005e011805b0046005c020844701fe174caac8ad326aa13541aa845908ba4884a2287e30e46046c3d792d3283206b40f080d48237135491084470a364d5422f811b03c61804277415188fe5512011c151004661bc0144151804661bc77040a784fa41ba011c023002e029c00b815f00460704020800902a236c40de415f8046005c020815f03620544357415f8382008c039801702be0634357415f804601cc00b8041038200fc01a85d100120d2403f815e836300fc0d841c18046005c02080a7038205465698c2d14de1a440a841c180e633d40dec14b01e213242e88ad32a663644bdb84d10efa1fcc3b882d52e0a1b6c0ea956d27d647320d8c4750f0217445698257243257541c68c11274614f429d969710061c3caec415184ea05442e887850802200c387838b23e5029e56980410d5e1744053419f85aa0e2a053c4750c76090489b8781014e4fe42f882790bf617d40f282ff25ca320a0c8c9391129008ec378022813f002486c402f8012435a011c023005e0c1a023c0091ee900be023802f008e008c004809f1e1d011e0238023031b002401f8ba91d463c449468001044e59fa0c4d18b2eed01fe3118eec808f008c0048f0b0046002477680090c4600d400482e11e1d008ec37801700461efc020c6b5007e1aca011c267004500be01f8017248a1aca011c0170d5e3bf401180170b921ad499a87ab15a63c647528f0919ea3c546798cef1d76017424585ed005e30b45378275071614dcab6402f8a5a10642bc818f00ce09143b0977705e6240448384b7096a21b48b7862b0c5a16f41304023802e2b4c78c8ea51dfa17b478b8f1519ea00ac0339777120224140c891892de2511200bc02f007e008c00b87bf226e572412085c9051e51a40f281f3238604c2017c047015201049878023005e011c020807f005e011c1a4407f80fe2c3c0c4404780822e84020930f0046011c0c68040808f3b840208047004606360c681b10eb21d5c00490ac831b010401187bf033e06342238c80833f008c02084470f7e1e54640418d867a0634361878e831b08f465f833d0f1e1b2436392bc831712142408ea8808361bc02041898f7e1e5472e800925622d2a028cf6504c23cda020c04100a200a206ec5ed242d014602883490081014eab68c2c80a3014c0288041013f00247518ced19d2616c13181bc80a30144029c307008101460208051045e070a028c04104fe008c00484851dda1d64088404b80123c2a020c04100fe57bc020802f2116008c03990870eae0142020cee1005f00bc03f95ef005e01cc020911900461efc033875b00e61e54025405180fe1efc0c44041805e01fcaf78040809701fc5a54041805e01fc01180730f7e019c3ca97c0805f3c6401780ff00825d1c023c02f008233d478a8f09031a086c78d4041a32a008c2e487bf00ce0f841178759008230ec86995331b22116492886ff0f221ce463b926b02fa477c0988c1503ba13fc04f40418046019c1f087bf0f2a0f4c020804a805f00bc01187bf1e2a03fca3b402f9e3200bc2a580ff00461efc0c780330eae011c028812507a60c5409f8abf169603743c7882b0e721cfc4398b4d0e662c32028c7570a961efc025cac9169605243ca40478eae152c3df944509ae2d2c021c795067e1e3a017c02f004603fc0a4813f0a961efc021833d0f1d010e1a380ff031e00cc16b8f190eae2d8c62280dd061620b48dc82c8805f008c017806707c21d6c2a587bf0f2a) (q (ReplayFast.packedGroup 6 0x814008c011003a0ac40654011802203460048e168197004413382a8803b061c1468283049e4d1c0c3828d2a120b6c065805d003a004424194c9116e452c0688e3f1c5e54aca4040d1803a532445c84833039032e008867b04ce106470780cb1c35007600e8187051a083c141401d830e0a34a84826700223a2416d81c280230a340f0827b04ce004404680d12306532445d881b1172225c00e94c9117e244424186292f4e5a6c2f4801b29561bb46608419053e34bc79e805f0a665b7214fc01b090652ac25994c91176206c45c92151982106414f40d19982034200ed67101320072008c01b090652aca6488b92d363304b938010853f0af4b9b97511e690046008936f1f35004625988370bc6106407a81472daa02cc79f8091073a189c008812b259244fa146c0091bfe120c13381e119825ca47554267851a3d8c133428d830e09ec26e82678012099c6ff401d803a0062138d5c9226e0c4c1e493c884cf09c413381e1045a09ec28b829e84cf0784241969b0bc600fc116827b04cd09c613881e104f60ab4046803f231a006c14642adaf02078414fc01b007e0a3680f8eac851309748cf427183c2532445f885922ee44da133c63b044a17c42c441bfa69245ca0c3c283030e594c14641a5af1a36f4a7982ac830f078414f8283051a4df4146818705b60a0c0d280a18276512c22e80a129410696133805103c20b6c0c3828d037e09c472f8e21090a04b4a51815d034909c6133805103c20a0c16d8187051a08e40df85b5294604ec0ae807108be0a240968270851308e42418e132b9e22dc8a592f500f509c6a51815d090606962da947f1172230493c88971092069406b96d509664cc42158e1f00022b8a133c283030e147c14641bf9c1e121402e8e4529f2390c24d981d1171061e0f082db050606fc13381868197383470f80cb1c41061e179818704e213ecb5c82890ec2157c8b788bd2b126002133c22104cd09c671f8e2f1d0e0b2cb8f426785e6056c04381851582099c7208e3102c238720dfc1e105b60a0c02882e1030e0bc4a7b82f3037e09c4173875724de0a2445c927925de09842af8e3508aa6072178c11505e10bce1798e591c7e049c71742f3836e0eac71c42f1801239cc17884190906532415e88b91c1a0174c0e42e185060b84110c23908f251849e2829904410bc67108e351ade39120dfce591c7e38bc7458e1b1d1a0f8c0df42e79c8e388c6b78e3685c30b6c0f08df51c0637cc6b78df680b708d422c845f2f7a08949b8913904ba31dc96984e102ba016a16dc28327a60a32165ce871266386a146c1e105190a0e0f0828285931abc00140e58276588c22e80e483c3078402882c900124204c358f5a85930b240f084dc859307840144285a26e0a641084227a2960a12111c4931f15062e0c595c483c353dc0f041e7ae863e620f0c22300a20b240048f8b0036089c2f1824b299222ec40d93c1066e079c0f0806885930144111848505e10ad6827967d2255037600d80dc844753dc1114227803659da111c10b044600247518fc70691088e0288ba92e510146028822705050146113827d044e0ad402881c588e649f411f96f680a30ad411380511ebe0b44113805121263d7c24282b508e65324a9e88b704ba452c93e823f2526088c8cc850923021194235815d1f8202340e295870652247c84842b58052089e11381bd044e014414f94c7044e0a32154c0091ced0a7e0048e72844f53dc1138051053e594c017429fa98e01ac00491090012007c9b380e92cfa441426a97411ede0a7a153c14328950a7ea6488b72296007ca6782b704ba355402b4227a9ee089c183429dad9e4c72113c0510092089c025827f053a00249d98f0e853b00247888ced0c5254f4a64825d1172015c90a84c70b8252da113c0510092012c113827f003e00247888ced1e1a18a4b3e80e9099a59942e78eb92b0e208490a94b6844f00241134293a58e003c9564291a7461ed43c183a4843f1e0c10f4285845237c20eec46f09b660fa028c051050601440ee827d050a00241688f5a850b077402880091eb6420c1428fbd0612420429694c92a7a08fc15e88b904ba1684007883704460494bab4285847e14220eec051005106de096812b1d61014602881b703b9087e3558ef283bb0a340ee80091c2e087c7158285041a3952142c52d007e39dc11c909517620cbc07483a72bf6543c1f7421f9c2e00fc73b8cb9196e11cc22083f701d2395410d836f1ce9086e096821b0049077600481dd051a39e470b8e2b26b6020c1d382851cee573c6b788b901d249e410f82611ca90a169d48d6f01d10776146800908820e9c07483f71cf239541428e7703ba573a146c0091bfd0a267098e391ade389a142d3a92a71099e11482e68387387c7218d6f1c6506de02881b70385095e12e8056848b08ec31d85fd226e584c149931c84570e744514227a7723c3a0dbc483036e089c07483a728fe002445c9279242a08ac75184cf041a3d9a115c48301d251fc45c921524f200241d3948f045611cc267820d25c23f2a115c01f090603a4a3f88b7229655c412e948f00123ae4b6c822a844f002411382ed26ce08ae004862919da3bb43b094c92a7a22e412e8235044a015c90a845f09864fec3284227a6ce3a8a10fc083161d06de024821f01d20e9c00482270456) (ReplayFast.packedGroup 6 0x6c2065c23f02cd014e0038045002e004c00880e90196002486b8efb007300240088f7500a600e2065c01104f9011602280070102004407040c1802235bc0f14047abea011a017c011005d014e0089226808b001c0048ea30026011402580e90022014404e86ce808b0024003827b171e33b40228046802714e4060849301ba030400e80130012034475140138026007402980c080ef097c8aa405380123a8c77684850012126c08895c5116e1d64000914b1e26526403b40138026032c00e80c101e208b4003800909260d4c29c8ced0c8229bc25e80cf00a617042cd40f181fa08b407840fd9d3a08bc74f40f1ac66616a065d4f70183465c05f80110216002476f8efb05623a8a05fc035008f001c011c0110d9d007600883068027001c0088023249a001c0088023010a086493080132cb6001c10c8011266608d414e86d10bbe4dc2008c00712320024751804700220074003831908460142008c0090022011e48c8006802312140238011007e001c00a831880ff08fc0e4406b802e03a2022c08507fe07440a480f102fa01149d640519ade002475c404580260112023d4f70023001c9878010802b001c00b80e91dbe3bb4ae88f0e8023004408c801100d6004400a8009000e005ca248f0a802b00440048f0b0022011c0748009215a001c00a907d07be029400490ad002a41f41319107045e54d2023c009008e00440038dc9002e021462783ff043229bca4683f301f9011e00880091e1600246e48353000e111c19e8fb8802300449af8006806b5f7400340118022007607480070182005a008c011001200748418f8b222612146b795d11fd642cca848f10803b002400885b5090600748408f892b9e02fcbbe88b7221a3fa48a5947302ba528c787401d8906002400885b52b9e18a445c88bf116e49e490a883712225e9c00e8473099e00d47b395372aea049403f8f38806b16d4ae788b9242a49e426784730c52120c45f89112f4e22dc8a58009000e06cc5c385e3304e19443a8875d008e55d42e18d970069011e3ae87510c5216d4ae788b70366120cbbe88bf12225e9c8a58009086a352401ac2c5022624bca3986050a5205a444489452c6d00760048ea3031e004404586af00ba16d44b98d9b0a5214acae784832efa18a445f89112f4e22dc8a588b9242a002476f8ce71d7257441629473022e3bb430281690d820cec43e833116190046008800700125124788401180220056a248006802300247518d6f090616d424e88b9242a49e4004818f06a6001c7878ced1d7208d499985e3002a584423e8eed2db229bc90540078022001c0de8007001237fc0038009003a39cc008805104f6071200ec0cb000e0024008805104f600742d383a71cea124c19482dc803b611c0048007003a004402886471caa00d402340cb800e002465b801d0022014473c81631ce606ac2d280cb01d2053c70b85a1045a41e4266831e819706ac003800902c639cc73c801100a200742d785b91cea39ec29c8159258239542f180ca8357001c0048e79003a058c739801100a2586c72a822f04b6607a0b1c009000e39e465b801100a200740b183a71c2e0a8c19241638012001c73c96b71972007424e8047117222dc72a88370652542471d8e2b025201fa062d14b063901fe241862900be4f8c0d581632659001e003801100a2002400e86471d4633ac67384852a7a097c131820b0936097478888bf116e22ec61688592296206c776807f2a3600ecb9e80c50515066e37f8a6c800f066c00880091eea0b44003419b800e0b44003801100a2082c0cd8329003a00440288647006a002494a8f6704ba08bc92b419b802232b40284187811a5862003c01100a200240038f7519824372003c01100a209ec0e28006819708bca1f400780220144004801d030e001c19494c9117222dc90a914b0195061e8338186800f11cc008805100120074174820b299222e445f88b71176216440d83e90076035cacc90ad000e1354b6a8fca800f120c00e862900220144296839d3076001c93b418b829a58520c3c01100a20024174801d1f16442400f848526d657447f583f72165032e9a98f852e6e3d9a023c01d0022014424e88b924f2485418d401d803a0aa4004801d00224ee4731401d80120074023911301960b440f940cb80120074787404780220144004801d299222dc8a593531f11007601f801100a20024462827b003a011c86e8dd104b217f49d298310246032a023c01100a253249dc88b722964d4c02340cba72a066c31c86b30ede0d6a00ed3b9060e00461338011003a032c0048e791cee616c2258dfe81a30b3461640cb81a2007600d81e1203e032c0f0801d04ce002475197292c3600d2065c1e1003a09ec13380cb011a00240748f851d465c6459b8f668197032c9b780110036007406581870315052e2e7814b233a134407a81d328220f1402741878012088c7c5843904fd037623b837a8197007400d80cb03ce078413d801d0196061c00d80f5028e037416b829b2db602e4a6984b3009e5a642d295230385037606e94d10b4e0bba0e1c5a70b663e920c3c01b003a062c065c00904fe3e1413381e1003a002400d91951e72032c7c691750bda571444e844f006a2424ada8c98819714b4004801b24de1d5c2d988b9117656cc93c881b09660984ba88f66803b))) (q (ReplayFast.packedGroup 6 0xdc604f808103cd0dae729814086d3190411f930b17250d8e00d82553022227c40e97ea83c71d643b081e286c3070c729815086bf122c20d805d10da189cae5435d802e01aa1adc01703a10d5612e830e869356641a443538eae19421a8d4f718250d3e12d8d6700550d3604c815f02764baa1a4c23f24fa0dec09d819885871904c2b82c300550d1611f930b15f10cfe729809e86732e34b668b68866f14b4141433182760bf6280809920ca09e417e8424865b20848b0432b82c25b44a2b9472818b23540624327811a460c04f432582520a0a17dc16105f50c8e060933903c10c862a385492bb252ba18fd41523310c76a8480668637451caf9807c85cf086411a96f505ce09beb0892cb04dd0c661ce882129010c5e00b81ce836309eca3181b085eb08bc7d941b1839e4ea403541138a5a044a062c491018906b60c181b0827b04f40d641978d9a0bd205ec0bd032d04de2a38136862b04b425f4313891e064a17bc13305ed044e2488112861f2084451952880fb452c8a3807d0706043a185d3f1269d0c1e0ae90b504510bfe11482ae85f705ac08542f3803642f2178c22f0886215cbcd42ef82c2045a016c53f00590b9e11a92cb034a09b41358450834b08d40d242e382ba058485a8282800300041e942e180020e4216ec0012d550b6e000835e85a3000420242cd80024b12165c00119750b160009124857b000465e42bb8002354215cc0011bbd0ad60008dd680cf000403342b3800233c2158c00119dd0ab60008f1a8553000467942a380023c6214fc001208d0a760008de085370004700428d80023b3a141c0011d7509fe0008f1c84fb00046f342678002378a130c0011bb5096e0008d6884b30004696422380023a0210dc00121fd083e000911e840b000489341f5800241120f9c001211907be000908683d300046c441e780023c520f1c00122390786000911683a7000478b41d1800239fa0e7c0011cc9072600090d4838b000487041c38002438a0dfc001205106f60008f76835700046da41698002439a0b3c0012241058e0008e8282b3000488d4151800242220a7c0012019050e0009040828300047ec411980023cea08bc0011fe504460008ff4821700047f840fd80023fba078c0011c5903a60008fe481c300047df40dd80024402068c00121f9033e0008e708197000478440c1800243ea05fc00120f5027e0008e7c811f000471e406b8002393a030c0011df9014e0008cf480a300047ca404d80023d2a025c0011f21011e0008f8e808b0004695403980023e0a01ac0011c3100a60008ea4804700047c9401d80023e5a00ac0011eb900461a297a2800f000400b900c8003001c00880010027518c0094001800209fa004c62f285500060048011003a096401194a50a060004008803f0029008e00380230002001c008803f003a518c0049082803b0004008803f021500568848d6f1fd5000601a801d002a00a494680012cee178c008803f03e900a600a8028803b007401ac01103de005600a94c9116e452c2428011000e44dc999825d0bc601e40009676802b001c00894630039004e01f80a48023004c0048f89006a00e4008961b0026001c004835d1ade03e4b698fe88023004c72e84850022002424d88c11092005488685af02d657ac95a9106802b004c0088485093623044248e5d001200541ae85b51ade57acbd08fe8802b004c0088485093622dc8a58e5d07be002423b8539002a54d403d822d02c258a47f440358022001c011c27b00d50056131839922250046009804d000e00540098eab0102231400880230575005600a8009000e004c01c824b1b420d746b780348073004c1a440359de23fa2011c1831d55005600a8035000e008c00a402f843207a200ac013000e005c8094013802600540178039008a011cb3088b9256a002402585ed112e10a425982e3000e08fc0b38f668097598445c927925da012a023c02f007201ac00340458072011402380091f0d011e2f68007090a176cc2d849b0002097445c88b7112e452c21494810966011c02880cb1cb50146242849b1172485493c985b04ba176c00085ed000e005c02882632ba24a5415a4051800e005c848860b08f9011e00380172c36396c023822f2e5e06fa023c1071f85011600380170572404201cc00704f62e3c0408011097100be00a8013005e0acc003827b002e002407482e31d4500be0038015002602fc00b80611dc500560098015003a001c13d8017002203a400490d9008a00e40174045800e09ec00b80e92cc2230442488bf10b216bc00480112c36427422196eb04ba3f5c0a18500802b004c0088007003a0144022801720e640246bf8d7b2e3641c47ac821b0b86598445c88b7106e0052022c053008e002402240538022027a028c011000e00cc2a5807308ee586ca2390732012170c7ac9661116e11842ae4045800e00440748f751b5a36bc86b80c10436050484e4015a29624c40e74013808a004c029804b011e0054003801701d216d491188b924f2485499d8897001217b4ab38429000212cc0288d29019e3d9a028c0071ade2b8c0ae80cb0012528c7e540158012001c00b80e91d46491c028809d0029023e0148151000e005c07485b50bda125c45c9279242a225c23e84290b8612cc065404b8096023c0048f8505620ce4c2d40cf84aa) (q (ReplayFast.packedGroup 6 0xfc15180030846019c97692790641030e001930f0266082403fc06526261334237930f051a032c0e980530566021c94b8823114a5414270807f09b217dc03392e527aa14d4061827f055604940cb82cc8267152c14d9653064d03961d8913281c7057407240b78916009c8fd407f89a2152c1a382d7028a055c0c282ff016e2b5c56885dd0de22b640e382ce80cb122c91c4003800601fca7b806501c603d467d81470b924654249803f0c82062c11f929525a21174928827704ea4dc489c85990b3e155c3689655231e0b540f540e381ea051c09f8cfb232e005c2e49195092600fcb0a80e704aa5b6cbb7826908be494425980912d2a178c8e380e304ba07dc06392d103aa0cbc0ae8133028207140e4852d2f1e0c3a099c1472c2a11741b184290322033a06ac27b009205241ff80e72fb207540be821680ff000c07a94f7002e019406a81c3062e04cc0e2864100fe050407bc01f25a20cbc5a98313012204ac134806681ab005c07a807f01aa04cc0338419002e00fc07b820f00b2088c08b801f02564ab4a3a831281ef019c0a3801701ee1d84320823f252a4c2c12e827504ee4dc43668557096605dc0d5810b0a1e05420d5c01f05ba1d842478079104249e42b0812b06d603820bbc76100d6143c078413381ea051c2e784d12ee2132404b956081ab005c06a803f06c6088a07bc017067e07ba06ac64100fe586c00b80f5185a5bb4bb7826925a209742f184b301220cbc06a82dd01da007c0818895229601e4247836081db07440788171228903560f080fd16a6027a03fd50901ea051c04c93ed2ee233ec01f864127ae4a5493e93630f2e09d422c845d05ee4d443879541037606e4914804080cb000ca7b8017007e018406982a31ca60a6a031c13301ea02140e580ed267e5112001c03f0005001e49c8854800753dc00180af037e018405380c9232e07140038067045e0f7c096876100ca05040b08641047e01fc1a28063067101961b7834d040a01940bb4007ae32001c04640c9814e06fc05781c302d6032403396c9256a0712064c1ab2e320954015c1ad0119000e01f800329ee00ac0648033011a465cb8c8067040202a402c81f5025a0f7c102811702c20354afd8839104a03da102c13b069a2b12100c0c900660234be38e53029e03848ba8161112a452c07bc44b2ab9032606480f700d6023411183272532019c11787610c820d1207bc0c9232e106400382db01ee045c02c821b03ea0584245802703c7048415040f780ce465c24980f70b8e078c0a182e9029e17b4bbb921506920d5494a41e380ce124c20c81e307be08bc10082050ec219041a48063068908161b680c08403019c20c81e3045e0b6c100876106d10806033822f07be0b6c07e8161047e0ce20f1c0e1017e07bc2458181804e01d603a8121a8ea0c6207bc06700820b843ca841103c6318a064c13b1ac23664249873508be528c0bf81810a8a026409d8121232e03e4172809d01ee4fb41a68a6d019201042e387ab2516134a064d5412e020c0c98383890192080206ac32f199900ae01594f70546394c069402ba9ee000c01580d4833b48341c540eba71e3fec93640d585460a3402980d305360a0c0b080cb2266122c01388271046216445280d5000a10fcb05941d09c2180c32082c303ce0674071806704fe09741bd40e5803e196489940ab81d620d2015c003005613c2021c6fb008500aea20829a800700fc001802b040a039415780ab03e90396072803301420232102c02b000653dc019808d2e3208141b0820e840b019c019808d01ca460c94b882124f2081408b80a9046e0162102c06725da0baa015c00300563b5472994f71d8d00ae00194f700560df4793402b800653dc00d92971042208c44b881b005502c68ba82a2815745d41138894805b10649a5402ba55e45d47724003807e000a003c2c32dda1b0cbd64003805a00ac9be8003011e088c0e88327011a01ac0b5830101ca019c0c280f102a604a456040038cf602ac17f8185000e083c0fa81170152016424782370a6204a42d580671266119c6bb815311ae069c1bb84312da248cc18883d9040a000c3fb87e7096e2dcc5bb8b0b0e39001e05580b1000e0abc7588143069e019c16d85ed2eee24cc48040b18156061417f80b102a207841308067045e1d8411f864126162f92130c261058502c605580b100ce0b6c175830125da46f407042eb80ce123c17f81ef07be08bcb1a40b181f2054c09f82c32f5a5bb2055c2e5096602ac10781f5015201640b585ab2a12019c09682eb2bd502ae09d8d610162096c11f8501259602aa058c13b01f2026405882c7064605440f085ed2a12019c1ef822f025a1d84ba4977686470b94259950900ce0c8c096830128b20dfe01380be86470c8c41085ed2ed10c362ea830d15b500ae016829b03ce074c1598053051a0a8c190927925da00ac033432182d62084140d133019500b6268802d06420a048c18155094e023407c9409008217742e685710fd61472140c29b03a60a8c14680530506032ca7b80d505860014168828086434ad4268802d030a0bfca7b808b15c100b6083802d0535093612683208317062c03f437d9ca63b8a1bdc22f174d0dd61ef876106e9035606580270bda10b444a86412296454ca05914d2c1603540e9437782d65b8217fc2fb05fd) (ReplayFast.packedGroup 6 0x171c13f86ad0eae00f42f1960106a6328c4808043066e430201ec03d2442144404397130b0d021606580270836135400282ad0c52124414680912442021418c861703fe04741414091800a0ab40658609004e106c26a8629092201742f19601010a03e4223851b09c21114451921502e65f142a7855119110216304805d0536021cc148b2f0a9a2ce203bc005055a00de065849100ba01da001c00500ba000c20c80bd055a124401b82a30c5203fc048852d10da2254049808501620a6a049c10500a60acc11a809302fa05ec10b95e9034a0794135819e812708d42e48101012a0664049859f0b3a1194276830b044902561ff8ef903b252340794093846a172489c81992f7a36f4232826d04d606d41814091817a024201bc0bd006e02468ca8282806f02f402982b301fe00dc14d808505cd00de07f80bd0006007c296801b000a0ab424882b10552063c2a581790c6218bc06a8095012602440b78177112e10ac25b88b1102200dc40b914b038100de00f953f2a4e00da048c54b000602f429680ff0b9203540498095000a0ab40bc862f0c6203d411d801b020a124415882a9031e02440c0831b112a10ac25b88b1102212446029527270502462a58003017a14b407f80d5012602540488005055a05e43178631047618ec9f8801b0922014c15982b10552063c0be817b06060c14086831b102e225421584b71162204406f93fe821b014c15981252645035607a823b0c76006c00f8105000a0ab424880530b9205b406a8225021a09749b9416d81ea041400282ad05620aa42e4818f02ba05bc0b6818102ee20dc94f4181824a077c0004179817a000c07f801f04760014156849108320e744109377233d0426197810928d905de4108819003e124403c953f006e0994ad140ff800a02f41568003002e034c179829a817b5e040bb80ff27a602a43148003002e01ac248841900ba465405e80e080df01bc0eb81db08be05f49f880f282ef001407f93d303e503fe13d8017000a000c07f80cf004e058c02e9195028e03c4296832d02e64fcc11140ff8036007c85e814712264fcc16240bd8a5a50bc4564077ac1e607445140038006001405e80ff20ce0ab40658077043a034a03bd067019603fc00282ad00ba01dc141815f8a5a60a203bc0cb00a60014156807704ae4ca207fc025000a03fc15682c52752137415640ff81fe0a8c065814bb05e22a4414913481ff03fcbc09367015103fe012827b26a63ecc411822d114a1424c178309043502f60018025053602f411181b109b902f601280cf000a058c14d9367043a01aa001c5c9029601840018479092202bc31480bd062e073c04180ff0392527420d8027265608ac0a040bd8006052c0308479015e18a422e84590b92057c0bc8141017a07220abc01f02ad057e2cf879b035e07220abc2630d090406080924a817b14b4001806100ba05cc41093d30179052e9bc806081ab03540004057ae82015a0a4c2bb00ae050209bc27b171e08d4137411f823e5b6419d823d2a0e392409b82d92321006600c81fb04f10516ba396f503ee505a09fc5272cc5030ea978eb0817b000c9a980a680ef130c2754003800605a2032c01702c500ceb9b876107be00cc02ac907040622641bc4033ae6e0f7cb6b4007891e04ac0c94005807e0014003800320ce0a8a012c017189e0152002c0070006419c00380330b9253dc00b802500060aa4158828301a60a6c00f80cb0916082c320928903ce14b40328855102e54fc01d800505da019c000822f02921564b0e825f01790196249835f03f21eac0204033800e000c833800729ee005c012800305520ac414181d301a6022414d95871042209c90a883710b2052c0f3820b00660bb40334033891e05c4117814908425ddc9408fcd07ae0f6c04a80930bca17ac3168076804b001c77a8002800f53dc0018007051a304c48c8002800f019401280cb00ca001c012c3510005001e013848b000e53dc032803301a60a6c1419451283a208c00291a0800f009400184e50196009400184e529ee0194046803f00660094249800301a60a6c26a82a30a8a5a7c033813f07be171c105800702910196001844700ca2e7c0014065800653dc16f4033804a00cc1469197028500ce01980c3018100ce019814500ce019401f94f7018607bc04f80fd07be5144413820b10b201640a4c22f05150516a7b8065011a000c0618b9503cd01960328002827f0a8c0338761025a02642a5827f0f2a16dc1f18b3f159a2c6c0af8ac71801030e0128493085e000a032c447261e2e7c0f34033804a000c26a8f6f03ce17040ee40258006030c26a80252b7601947b782ff02660b6c0198eb105d2050c013864125920a82019c00302660b6c0328033027e0344085841b030104fe033803f0b5604fc10d8c8726fa02a209fd2ed11ae452c94b83f1019d04ce239820d030d00ce17f800308e6078404f80fd252e14c441088372b320b6c450810e804b030c01f867b051a074c15182a90562079c247816b0a4e16ac0998283030a0c94019829b010e007c94b830d054220943df88e7004a59d2019c28d03ce04cc1928283006616ac293816b091e000c213893308ce35dc19088d7034e20dcb689233062256f4374800b0352162a099c03f05460a3400184d502660a6c94b882124f24bb4b4f80668267)))) (q (q (ReplayFast.packedGroup 6 0x211c0d3801f000e01942488117030a0a841a5823916d102162f697c48057001c13d804905760b9c078400f82760d1c02d800704f60124032800f00560aec08b82390c521d84036808708be042c9f89325033a08e4036845f08ba1164666930b2272167c2d184f9165100ae02d800700ca1244296800d02c2119c0018239041e06142d58933159e069c46b802a801f04ec02d800700ca020404280f104460036048800d001d021609d805b00ca124400f8085022e000c2968161056e083c23382a1104216ac93c95c0810b007c09d80650c52021c007810b0276001c074974100ca01e49c9814880f3024c032400f8922003c048405b800e518412985031ec611e4142402b86ca48ca003c065012a098c24880070056016ca51815d00f6208490a97370639016e0158007012a0194a8480672e6e01e40c68901018a0aba015c0070056005c04a806529f2088c07a8ef526a623bc057882109664c82015c00700060254032950929f2019c107811b03e9001e04a80650056019c003973700f2063448081131d61001e0018007000a0274107402b800e3d8c0429847000e019404a8263092218a4015805b014a070c05e81be814b0254032852d039a1244314826300b6001c14382e9017a0d6a015d7190486042c15d80bd0055001e04a80650922017400588211052485400380a5022e18a4b9b802d00ce611c0a040a5800a001c2bc8065012a002c41288e7092205c409f82c88017098c9a9947327de03c400b8228800f617c04a80651ec6019c08d852704c6152c00580072f023ac2005c5790016007c076801705b6030a04ac065092202547b19509308e02a407080a70c5210641ce80911042053c1ae80bd2b0e054204ac00500ce0254054809d848e029428b409583d2012403280050c520254070813b013a053c04382fd02a1027609d809900ca18a40f48049092201748ca80f506ba3bd40a888ef27da007c05384c5232200b44149377252502560328629025602541ae80bd003e0a4c0a8409580ca053c048841b017d0246296862909220c6404d800b10765fca043d2ed0366235a042c003041d01e600b80652e6e24048a59353126e033a02dc05b001a003e007941c80cb0014032811100f2123c0424079800a01940888079010b02140b34079800a019408882ad0af201e409280872c5e512c14f845d025a04f40334087824a00141568065022208fc93e850108be613413c81fb023901e603c8091010e00140328111055a04ec9b0409180f200140328111055a021c0418081053e058c0b585ab003e0c7c1db9458810f191c00280650222099c14e82ad0a9607cc043829f026a047c11f927d00ce117c3b0822f25a24fe45c9819b24e1021e002806502220ab4180831c80f300141568065022253e41624065800a019424580dc80cb0014032829f02c204a4156807902c6007ca0e82a1001e048203cc005055a2464002816901ba009c032829f00f20ab2032c005055a02f407a814727a6059c032850701ed021601e800504ce0a740428031a94604dc08e809102fe09ac0184085807a0014133829d066101a601e82390006021c033818d009204b43b084910a8a191c2a594a32866026409d934d012205fc1a1806904ba09ac14a8389010a505c07d88210966466c93c8bad16aa068c998409184721514ba0809902764d34a25809108be4fb49f89416812709749944091a3220892043d50900790216a2994a280f31064094816103c5000e03c82b91bba00f410d80870006088c03ac08105cd000e01e823f000a01e41628491000607d403a80af0b42182405b813b05dd01d6013841b010a01d408b408780f2086c05480051b560b12042d4a3013204ec0714079807a11e400180791ec6463404694f9050901e601e800500ef518c052405b82c20e741ab403d807a0a8c03b807901960014156805b20ea024202dc5c7000a0ab4355805302960a6c09b805b042101e603c97ef050501e601e82a30006010c0308419000a0ab4248828d010a208441b839d2bf6189c1978cde80ef000c146827f00ee01e4bf78283010b55bc0654079800600f4151804300c20014156828d104a211c410883724f216dc20c849105620aa4bf78283064a14b40b096d12bf60e7412481a70abe12dc25a862f28560cca03bc07700060a3413f85b7000a0ab42488067025a0f8c3ad80791042209c41292791102244447188470abe114c2968283010a034c045841104c62c543ec861b0d05021613f80670eb6000c14683e3025a01dc01e82a3047604bc0ae9691065e0dcc16381ea80f309fc033875b00060a3409685b7007a0a8c00282ad0922021c421887f11ae157c292852d05060264042829b003e0c5403c822d0511021604c800304fe1d6c14683e3025a021407c80cb016a0b1c1b9832f2d2205740724091800a0ab4069893701950216001828d04fe12cc0428067076a235c043d153000a0ab4b0780ca810b12cc001828d04fe16dc00282ad010a0a6cbf7828308060ada042c003007a0a8c00282ad051a032c04e807d804e124414183250a5a058419596d101a6235c11d807c80ef032c001803d05465d0400282ad051a014c159960f11465724aec8837065e0d0cafd828280870014156935f0196052c14d403d800a0ab4001854b00ba191c314807700c213540658609010a) (q (ReplayFast.packedGroup 6 0x97411a8010804f00bc01640118b8236f4112874508ca117c32180db004e52b489c8010805f002c21380cb0c8e4e4c7779329053608b412e82192de500b600282ad001a00140b3801fa32e0066002800102b200040f38019000207bc00080c1003e00040e2800b0c8e4e4c367809e803f000415a800d03c2002c994825d00ad006600c8049001a00040f781e1056a050c12785c9010605341ff806e8033000400c818303dd0066a84800101fa000404f800b00020adc41088972b3211cc8ba81c4801b00640028001001a4ad40ac4019803e00360068019001618a40ab879d04f615e40164019801a15e4000802f003201240f3806105f201fa00fc005055900660178005055a002c20c800d003e18a49568019005e15e400081e701760a0a00cc02f000200640f397b70505006600c800a805f000495a81ef005e03f4b178001005e03f42bc80a0805f0014000815902e2030430480b6803318a4109800d801a000400c803109aa56ec04f8155005d00c60068049000200c415a809f03de0dc41734031803200342bc800b000a05548c18031020e00bc04081f301c2029c314841906fe4ab2017c477289601aa00cc00d091e002c002800100ba0ab40f3829b01a618a4a20802f261e0a0c14680610a6210644558fad11ca2404907827f032a019c16882072f360d64042400d800209ec006801903ce4c3c14d401989aa0004add809f064e0b2c17c400d801a09ec005800500020ab40f3829b00c2510400b828300320a32006c001001a4ad404f400d84f615e400586470002005c064800d02d60c1c0a1400d807a0034a208036801b00f402181552c360032021c00b000a00040ac801901f900362bc827b002e06140058647000a019c0068111024e1abc5b8403d84f6005c00092b5028500de000800502b20c74006c00b07be0032018c073260a01aa016c0050c8e0b22015c74b0011006629882be801b08bc0059785018a2152005c00b0002016495a82a28017006400081e70016001415980530056003401e9532801b173c89b95c90792090436b81230bea00349f3817503fa04e414c82972f95002e002913700165e54091400b80320a3400081e7000a0ab4015913704ba014c159803104fe00f401b85c103a6002c016403d84e2090431d87870eea4c2c36d80db09d6125201bd5c9226e0f249e48475237d00c6ae4913707924f24a3d402d8032074c0b58005055a1244a02402ba26e57241e4805305660512013c5cf0981006e04580170111006600c8f6300cd00669f98347028e00148c68077011a54e4110400d8da2190c9b8400b904a239c413891109221e742d8816b30361232004c085231645d2003c3410031000e9e6982e8003003400580090006032c0138007020a00f40e98065000a152c00d812500020ffc1288291043e09fc2d493c703d9006e00680090006032c013803d03a6001c293926303a605c4087832f1969003600180cb004e106c01e81d3000e0194c2782a28017001c001828d00ca002c03080430019002e001828d000e0194005800d801a0a8a005c00300ca032c01e81d3000e05c4293828d025216ac004827b004e106c08284910a960174323807d0c7608ec25a84b70636235c2af800b08ae22d4103883910520424bf9400b820a06140e9817105620aa4318862f1112213449d800b068e056c1188b68801708cc3b280ef17bd002600180cb004e106c01e81d3000e041429382b105520194248805d01a6002c4108825105220dc473809b0546006c14680430b5608dc2c595fb00c25d1419584e3005a1e7c39984b70011006e0018065007a074c00381050016032c41188a5002e60bc14d400b8016034a003c065000600f40e98527092200ac02e801b104222ac003828d0b5605ac41288e70b1a19f441188a50aee032a00dc00300360a8c01e81d3000e0a340b580650922426c06993c700f5006e0328003007a074c003828d02d6149c015809b10520a02003c00305060194001800705463bd401b8060800f00c41228003056600f4003803103a6014c030805b04fe576c136826b00ce03cc00d80630535006e3ad801b2f62311a02dc0030566001c01880530d56093402982b304d60bda018c0070006019400280d3002e0a3c14d8241219a0bcc0304007a26e000c01e81d30a4e014c1598065092201741518629000e034c015886f12125b64992806708ca117c23587612f8a02142f18061255210ea015c0030836032a003c003007a074c293806504f6098c00b80890536256c10a4003800e4f4c001400f816602e404b82d28007000c0338153000e093c038845f01465c42001c06500b6000c09681f5036e049400384910496512c90185a108ba023c0df94a102ba4e148cc400380b6001c13d804900ca124402e800304b607d4314800f1d6214b401581bf083221b444a917500ea023a015d449011e60a4174400f84b609ec02480310141000e007806500060034015850100f203a2015c00f000600ac032800709220264050944b24b605748cc8825108e04bc03492510b8e09f2034c00700d20192015c0650c52021c003802b2406074415e827b009200c2015c065001a001c07880810055000e007805b000e000c90182228007016c001820f0b5605ac007806509224a5c18f882101ae49e40668003041e05ac2d59297104a) (ReplayFast.packedGroup 5 0x2b400780c7074655fc098402b825600aa018c125029a019c015c22f058100a6003801d00523bd40124029800e0074001801b006600fc0098029113645bc9ab84b32fa500a601680290065001e016800b031e00640038133004a054c019803f0026005c00095992e321174046802b0156008a015c2d72fc24d34b5282172fb1001e002800b006600fc3df854b0f2a063c009800d011a104496f4005a9ee00ca001c0190006419c0124003800600c4009800700ce002c00293d3003f00bc0064007800e007c0058005065200949be800d0062004c8ae801480070064001802b06ce007a019c01f000e0062018c007007e007a003c0070026091c018800b000e145c0094031800e004cb2b80070026002ca9c90608057001c009800303e2000c003801300165aba003c00700134ad400140078056019c3b08007001600140048025289a008c00a805f02bd00ae003824b00160014b8c82d7041a054c01296db054a00ac1d440078cf6001c12a9599066a5b6a003c67b006603d40a3800d0016001400b800100ce001c095802301323bd447793ed004a12cc26280310bc65cc411f81a0800f019c3b0800d045e00cc0a3867b24fa08fc280845f17264b449858099000d00ce006800b011a0074b8c8067045e04b401940318312040a017c5ed031245d2016c00b000900a601f91750025009e2e995248003000412c4025800206f2011c0010231007e0008050803b0004026401b8002012a00bc00100890056000803880270004011401180020072006c0010029002e000800b002e013400a800d0046004c033822f07be004400f801b004a011c09687612eee0154b7340258016004400f92b50035004600080110051007e000801300ce0034011800b002a005c0268019000208bc11f9363199a01b4092832f08ee011cbbb888706e9004e0098019800200a2009c00104b209540d640118002003401185e30bda2e1c0de400d8002004c014400b8002418c0144005800200d2001c04700030034001800b000a00040ac821d01810036006800300160014156821d019500368cb800d000a059c0018263002209ec006800b06b60744157930f0386586c1788e5a8023000c006800b2c36396c17a800d000a059a001c003002200340a840038032134400c800308ee511c0088019000611dc0168491001a007c2e782af03a200948cc82a705f50096008802d001a009200fc011000600b400c800d271a0744085801f01060abc15b802590462294c1780d0803f000c8c180188023007c001c0d300060a34065802d0032182417180b68007032c00681d300a601240168019004e0184012829b0006))) (q (ReplayFast.packedGroup 3 0x40088033004604a400a801b030a059400586a916e1002e005808d158100560168001002200cc01f801301d60054139802112260032007c1530016586406c8070800f00140058132800b00cca7b8007004a002c0028c130031001e003801d000b00140a38018800f00b40028125006600fc00980670ec200040088007005a00cc01f8013003e019a003d175113645bc9198115003500160338033007e004c01694f7001a00bc01293890031000600c80290046001c00e800300361efc0058033007e004c00b8001000a0034320929525a20cbc8db803126c600ac033833d04ea09dc3df803f2dea03cc07382d70082) (q (ReplayFast.packedGroup 1 0xfc009802d001a082c3209509065200948ba889f103a615c61683c9009e00ec06b8026800f0014007845d2a060014007845f08ba054c0038025003a) (ReplayFast.packedGroup 0 0xc8009003200cc9be80070006001400080110066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40294 : (runProg 6 (evenMask 217) (s40294,get4 s40294 0) p40294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3312,Z7390,(R u1 Z3 1)⟩,⟨(R Z985 u81 81),(R Z4355 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1648,(R Z5408 u56 56),Z1648,Z1648⟩,⟨(R Z2588 u116 116),(R (R Z6723 u6 6) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z391,Z3599,(R Z7657 u99 99),Z391⟩,⟨Z1206,Z4620,Z1206,Z1206⟩,⟨(R u37 Z1960 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2827 u56 56),(R Z6860 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3810,(R (R Z7774 u99 99) u104 104),(R u108 Z610 108)⟩,⟨(R u91 Z1392 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),(R Z6090 u6 6),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),(R Z6996 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z766,Z4060,Z766,Z766⟩,⟨Z1530,Z5081,Z1530,Z1530⟩,⟨Z2394,(R Z6457 u99 99),Z2394,Z2394⟩,⟨Z3198,(R Z7136 u71 71),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,Z7441,(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),Z4436,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5484 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2662 52),(R Z6746 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3642,Z7691,(R u65 Z450 65)⟩,⟨Z1242,Z4676,Z1242,Z1242⟩,⟨(R u57 Z2067 57),(R Z5863 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2857,(R (R Z6891 u6 6) u71 71),Z2857,Z2857⟩⟩,⟨⟨(R Z669 u69 69),Z3858,(R Z7810 u104 104),(R Z669 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),(R Z6130 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3094 108),(R Z7024 u6 6),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z793,Z4132,Z793,Z793⟩,⟨Z1548,Z5127,Z1548,Z1548⟩,⟨Z2433,Z6510,Z2433,Z2433⟩,⟨Z3232,(R Z7164 u71 71),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z173,Z3465,(R Z7462 u104 104),Z173⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4504,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1788 u36 36),(R Z5634 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6788,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3696,Z7718,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4751 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z6018,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2929 57),(R Z6929 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z3881,Z705,Z705⟩,⟨(R u85 Z1487 85),(R Z4888 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2313 101),Z6246,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R Z7067 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z816,Z4200,Z816,Z816⟩,⟨(R u91 Z1580 91),Z5166,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2462 108),Z6561,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3265,Z7337,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z287,Z3566,(R Z7635 u104 104),Z287⟩,⟨Z1156,(R Z4564 u36 36),Z1156,Z1156⟩,⟨(R u101 Z1894 101),(R Z5747 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,Z6838,Z2792,Z2792⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3749,(R Z7742 u104 104),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,(R Z6060 u6 6),Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R (R Z6974 u6 6) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z726,(R Z4004 u8 8),Z726,Z726⟩,⟨Z1513,(R Z5038 u56 56),Z1513,Z1513⟩,⟨(R Z2354 u38 38),Z6310,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,(R Z7115 u71 71),Z3178,Z3178⟩⟩,⟨⟨(R u82 Z924 82),Z4288,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1621,Z5217,Z1621,Z1621⟩,⟨(R Z2537 u81 81),(R Z6622 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3294,Z7360,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3316,Z7424,(R u1 Z8 1)⟩,⟨(R u52 Z1007 52),Z4368,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1652,Z5436,Z1652,Z1652⟩,⟨(R u52 Z2600 52),(R Z6729 u6 6),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3613,(R Z7662 u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4636 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),Z5797,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,Z6871,Z2834,Z2834⟩⟩,⟨⟨Z630,Z3816,(R Z7785 u99 99),Z630⟩,⟨(R u27 Z1396 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2262 108),(R Z6094 u6 6),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7001 u6 6) u99 99) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4084 u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1536,Z5089,Z1536,Z1536⟩,⟨Z2403,(R Z6464 u104 104),Z2403,Z2403⟩,⟨Z3202,(R (R Z7142 u71 71) u99 99),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,(R Z7445 u104 104),(R u1 Z103 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4452,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5505 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z6769,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z497 74),Z3651,Z7696,(R u74 Z497 74)⟩,⟨Z1246,Z4692,Z1246,Z1246⟩,⟨(R u121 Z2096 121),(R Z5871 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,(R (R Z6896 u6 6) u71 71),Z2894,Z2894⟩⟩,⟨⟨Z675,Z3862,(R Z7817 u104 104),Z675⟩,⟨(R u91 Z1428 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),(R (R Z6136 u71 71) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3106 57),(R Z7029 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4152 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,Z5136,Z1552,Z1552⟩,⟨Z2438,Z6531,Z2438,Z2438⟩,⟨Z3240,(R Z7171 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z177,Z3475,(R Z7467 u104 104),Z177⟩,⟨(R u82 Z1132 82),Z4520,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5661,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2758,Z6818,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z548 91),Z3716,Z7724,(R u91 Z548 91)⟩,⟨(R (R Z1328 u10 10) u18 18),(R (R Z4764 u8 8) u56 56),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u74 Z2150 74),(R (R Z6031 u6 6) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2933 121),(R Z6935 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z709 74),Z3886,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,(R (R Z4898 u8 8) u56 56),Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R Z6257 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R (R Z7073 u71 71) u99 99),Z3155,Z3155⟩⟩,⟨⟨Z820,Z4228,Z820,Z820⟩,⟨(R u91 Z1590 91),(R Z5174 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2468 108),(R Z6580 u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3271,Z7343,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3572,Z7641,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1170 u21 21),(R Z4580 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1899 101),Z5751,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z6843,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z593 74),Z3756,(R Z7747 u104 104),(R u74 Z593 74)⟩,⟨(R u91 Z1379 91),(R Z4796 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),(R (R Z6066 u6 6) u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2952 57),(R Z6981 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z732,(R Z4020 u8 8),Z732,Z732⟩,⟨Z1517,Z5058,Z1517,Z1517⟩,⟨Z2371,(R Z6320 u104 104),Z2371,Z2371⟩,⟨Z3182,(R (R Z7120 u71 71) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4304,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1628,(R Z5272 u36 36),Z1628,Z1628⟩,⟨Z2547,Z6654,Z2547,Z2547⟩,⟨Z3299,(R Z7367 u99 99),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7429,(R u1 Z18 1)⟩,⟨(R u82 Z1016 82),Z4396,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1656,Z5452,Z1656,Z1656⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6736 u71 71),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z406,Z3619,Z7673,Z406⟩,⟨Z1233,Z4652,Z1233,Z1233⟩,⟨(R u37 Z1974 37),(R Z5847 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2841,Z6876,Z2841,Z2841⟩⟩,⟨⟨Z643,Z3824,(R Z7790 u99 99),Z643⟩,⟨(R u27 Z1400 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),(R Z6100 u6 6),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7007 u6 6) u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z778,Z4100,Z778,Z778⟩,⟨Z1540,(R Z5098 u56 56),Z1540,Z1540⟩,⟨Z2414,Z6482,Z2414,Z2414⟩,⟨Z3206,(R (R Z7147 u71 71) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3437,Z7451,(R (R Z139 u71 71) u99 99)⟩,⟨(R (R (R Z1118 u6 6) u18 18) u21 21),Z4468,(R (R (R Z1118 u6 6) u18 18) u21 21),(R (R (R Z1118 u6 6) u18 18) u21 21)⟩,⟨Z1750,Z5529,Z1750,Z1750⟩,⟨(R u37 Z2714 37),Z6774,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3666,(R Z7702 u99 99),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1250,Z4708,Z1250,Z1250⟩,⟨Z2112,Z5966,Z2112,Z2112⟩,⟨(R Z2909 u104 104),(R Z6917 u6 6),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3867,Z7846,(R (R Z697 u6 6) u10 10)⟩,⟨(R Z1468 u21 21),(R (R Z4872 u8 8) u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u37 Z2291 37),(R Z6146 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R Z7036 u6 6),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z807,Z4168,Z807,Z807⟩,⟨(R u27 Z1559 27),(R Z5152 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,(R Z6536 u99 99),Z2445,Z2445⟩,⟨Z3251,(R Z7298 u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z187,Z3539,Z7478,Z187⟩,⟨Z1136,Z4536,Z1136,Z1136⟩,⟨(R u37 Z1881 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6823,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3722,Z7731,(R u91 Z557 91)⟩,⟨(R u82 Z1344 82),(R Z4771 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6042 u6 6),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2939 121),(R Z6940 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R Z3976 u8 8),Z713,Z713⟩,⟨Z1505,(R Z4902 u8 8),Z1505,Z1505⟩,⟨Z2335,(R Z6264 u104 104),Z2335,Z2335⟩,⟨Z3166,(R Z7079 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z824,Z4244,Z824,Z824⟩,⟨(R u91 Z1597 91),Z5180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,(R Z6596 u99 99),Z2477,Z2477⟩,⟨Z3280,Z7350,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3579,Z7646,(R (R Z298 u66 66) u69 69)⟩,⟨Z1181,(R Z4588 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1937 101),(R Z5771 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,(R (R Z6848 u99 99) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z602 74),Z3760,Z7758,(R u74 Z602 74)⟩,⟨(R u91 Z1383 91),(R Z4801 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),(R (R Z6070 u6 6) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),(R Z6986 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z739,(R (R Z4033 u8 8) u56 56),Z739,Z739⟩,⟨Z1522,(R Z5069 u56 56),Z1522,Z1522⟩,⟨Z2378,Z6340,Z2378,Z2378⟩,⟨Z3187,(R Z7126 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z941 27),Z4324,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,(R Z5294 u56 56),Z1632,Z1632⟩,⟨(R Z2566 u18 18),Z6706,(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3304,(R Z7372 u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3352,Z7434,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u82 Z1027 82),Z4420,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5462,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2646 u99 99),(R (R Z6740 u71 71) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3635,Z7681,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1237,(R Z4660 u56 56),Z1237,Z1237⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5852,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2853,(R (R Z6885 u6 6) u71 71),Z2853,Z2853⟩⟩,⟨⟨Z660,Z3837,(R Z7805 u104 104),Z660⟩,⟨(R u27 Z1404 27),(R Z4856 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),(R Z6112 u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u52 Z3063 52),(R (R Z7013 u6 6) u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z784,Z4116,Z784,Z784⟩,⟨Z1544,Z5115,Z1544,Z1544⟩,⟨Z2429,(R Z6501 u104 104),Z2429,Z2429⟩,⟨Z3210,(R Z7158 u71 71),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3446,(R Z7456 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),Z4488,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1762 u66 66),Z5596,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u101 Z2734 101),Z6782,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3690,(R Z7707 u104 104),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4724,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2138 u44 44),(R Z5995 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z6923 u6 6) u99 99),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z701,Z3875,Z701,Z701⟩,⟨(R u85 Z1475 85),(R Z4884 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2304 101),(R Z6158 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),(R (R Z7059 u71 71) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z811,Z4184,Z811,Z811⟩,⟨(R u27 Z1566 27),(R Z5156 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z6546,Z2455,Z2455⟩,⟨Z3260,Z7332,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3550,Z7486,(R Z191 u66 66)⟩,⟨(R u82 Z1140 82),Z4548,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1889 101),Z5735,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2781,Z6833,Z2781,Z2781⟩⟩,⟨⟨Z570,Z3743,(R Z7736 u99 99),Z570⟩,⟨(R u82 Z1351 82),(R Z4776 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2160,(R Z6054 u6 6),Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z6945 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z717,(R Z3992 u8 8),Z717,Z717⟩,⟨Z1509,Z4988,Z1509,Z1509⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨Z3173,(R Z7108 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z828,Z4272,Z828,Z828⟩,⟨Z1614,(R Z5188 u56 56),Z1614,Z1614⟩,⟨(R u57 Z2493 57),(R Z6610 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3290 u56 56),(R Z7354 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3594,Z7651,(R Z323 u8 8)⟩,⟨(R Z1199 u71 71),Z4604,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1941 101),(R Z5778 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R Z6854 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3783,Z7767,(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1388 91),(R Z4811 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2254 108),(R Z6080 u6 6),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),(R Z6991 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,(R Z4044 u8 8),Z754,Z754⟩,⟨Z1526,Z5075,Z1526,Z1526⟩,⟨Z2382,Z6452,Z2382,Z2382⟩,⟨Z3194,(R Z7131 u71 71),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z971 91),Z4340,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R (R Z5378 u36 36) u56 56),Z1641,Z1641⟩,⟨Z2584,(R Z6719 u6 6),Z2584,Z2584⟩,⟨Z3308,Z7383,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3313,Z7395,(R u1 Z4 1)⟩,⟨Z989,(R Z4356 u56 56),Z989,Z989⟩,⟨Z1649,(R Z5412 u56 56),Z1649,Z1649⟩,⟨Z2594,(R Z6725 u6 6),Z2594,Z2594⟩⟩,⟨⟨Z393,Z3602,(R Z7658 u99 99),Z393⟩,⟨Z1212,Z4624,Z1212,Z1212⟩,⟨(R u37 Z1961 37),(R (R Z5785 u36 36) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u56 56),(R Z6861 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3811,(R (R Z7775 u99 99) u104 104),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),(R Z6091 u6 6),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),(R Z6998 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4068,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1532,(R Z5084 u56 56),Z1532,Z1532⟩,⟨Z2395,(R Z6458 u99 99),Z2395,Z2395⟩,⟨Z3199,(R (R (R Z7137 u71 71) u99 99) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7442,(R u1 Z99 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4440,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5490 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z6747 u71 71),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3644,Z7692,(R u74 Z488 74)⟩,⟨Z1243,(R Z4680 u56 56),Z1243,Z1243⟩,⟨(R u57 Z2070 57),(R Z5864 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2858,(R (R (R Z6892 u6 6) u71 71) u99 99),Z2858,Z2858⟩⟩,⟨⟨(R Z670 u69 69),Z3859,(R Z7811 u104 104),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),(R Z6131 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3097 108),(R Z7025 u6 6),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,⟨Z1549,(R Z5128 u36 36),Z1549,Z1549⟩,⟨Z2434,Z6528,Z2434,Z2434⟩,⟨Z3233,(R Z7165 u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z174,Z3469,(R Z7463 u104 104),Z174⟩,⟨(R u85 Z1129 85),Z4508,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1789 u36 36),Z5636,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6790,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3707,Z7720,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4752 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z6023,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2930 121),(R Z6930 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z3882,Z706,Z706⟩,⟨(R u85 Z1493 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),Z6250,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R Z7070 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z817,Z4212,Z817,Z817⟩,⟨(R u91 Z1584 91),Z5169,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,Z6564,Z2464,Z2464⟩,⟨Z3267,Z7338,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z288,Z3568,Z7637,Z288⟩,⟨Z1158,(R Z4568 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1895 101),(R Z5748 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2793,(R Z6839 u99 99),Z2793,Z2793⟩⟩,⟨⟨(R Z590 u44 44),Z3750,(R Z7743 u104 104),(R Z590 u44 44)⟩,⟨(R u27 Z1372 27),(R Z4782 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2181,(R Z6062 u6 6),Z2181,Z2181⟩,⟨(R u57 Z2949 57),(R Z6977 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z727,(R Z4008 u8 8),Z727,Z727⟩,⟨Z1514,(R Z5052 u56 56),Z1514,Z1514⟩,⟨(R Z2355 u38 38),(R Z6313 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3179,(R Z7117 u71 71),Z3179,Z3179⟩⟩,⟨⟨(R u82 Z927 82),Z4292,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1622,(R Z5218 u56 56),Z1622,Z1622⟩,⟨Z2541,(R Z6624 u104 104),Z2541,Z2541⟩,⟨Z3295,Z7361,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z7425 u99 99),(R u1 Z9 1)⟩,⟨(R u52 Z1008 52),Z4380,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1653,Z5441,Z1653,Z1653⟩,⟨(R u52 Z2601 52),(R Z6730 u6 6),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3614,(R Z7664 u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4640,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1971 37),(R Z5798 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2837,Z6872,Z2837,Z2837⟩⟩,⟨⟨Z639,Z3817,(R Z7786 u99 99),Z639⟩,⟨(R u27 Z1397 27),(R Z4843 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2263 108),(R Z6096 u6 6),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7003 u6 6) u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4088,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1537,Z5090,Z1537,Z1537⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨Z3203,(R (R Z7143 u71 71) u99 99),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,Z7447,(R u1 Z104 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4456 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5506,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2706 37),(R Z6770 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z498 74),Z3661,(R (R Z7697 u99 99) u104 104),(R u74 Z498 74)⟩,⟨Z1247,(R Z4696 u56 56),Z1247,Z1247⟩,⟨(R u121 Z2100 121),(R Z5954 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,(R (R Z6898 u6 6) u71 71),Z2900,Z2900⟩⟩,⟨⟨Z681,Z3863,Z7835,Z681⟩,⟨(R u91 Z1429 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2284 37),(R (R Z6138 u71 71) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3110 57),(R Z7030 u6 6),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4156,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,Z5141,Z1553,Z1553⟩,⟨Z2439,Z6532,Z2439,Z2439⟩,⟨Z3245,Z7295,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z184,Z3512,Z7474,Z184⟩,⟨(R u82 Z1133 82),Z4524,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z1878 37),(R Z5671 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2760,Z6819,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z550 91),Z3718,Z7725,(R u91 Z550 91)⟩,⟨(R Z1330 u10 10),(R Z4765 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2152 74),(R (R Z6032 u6 6) u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2934 121),(R Z6936 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z710 74),Z3888,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1502,(R (R Z4899 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2329,(R Z6258 u99 99),Z2329,Z2329⟩,⟨Z3158,(R (R Z7074 u71 71) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z821,Z4232,Z821,Z821⟩,⟨(R u91 Z1591 91),Z5175,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,(R Z6581 u99 99),Z2471,Z2471⟩,⟨Z3274,(R Z7344 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3574,Z7642,(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1175 85),(R Z4584 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1901 101),(R Z5760 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z6845,Z2797,Z2797⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3757,Z7754,(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1380 91),(R Z4797 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),(R (R Z6067 u6 6) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2953 57),(R Z6982 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,(R Z4024 u8 8),Z733,Z733⟩,⟨Z1518,Z5065,Z1518,Z1518⟩,⟨Z2374,Z6326,Z2374,Z2374⟩,⟨Z3183,(R Z7122 u71 71),Z3183,Z3183⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4308,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1629,(R (R Z5273 u36 36) u56 56),Z1629,Z1629⟩,⟨(R u52 Z2552 52),Z6656,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3301,(R Z7368 u99 99),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7431,(R u65 Z25 65)⟩,⟨(R u82 Z1018 82),Z4404,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1657,Z5457,Z1657,Z1657⟩,⟨(R Z2642 u116 116),(R Z6737 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3620,Z7676,(R u1 Z417 1)⟩,⟨Z1234,Z4656,Z1234,Z1234⟩,⟨(R u101 Z1998 101),(R Z5849 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2842,Z6877,Z2842,Z2842⟩⟩,⟨⟨Z644,Z3830,(R Z7794 u99 99),Z644⟩,⟨(R u27 Z1401 27),(R Z4852 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),(R Z6105 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7008 u6 6) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z780,Z4104,Z780,Z780⟩,⟨Z1541,Z5100,Z1541,Z1541⟩,⟨Z2415,Z6494,Z2415,Z2415⟩,⟨Z3207,(R (R Z7149 u71 71) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3439,Z7452,Z141⟩,⟨(R (R Z1119 u6 6) u21 21),Z4472,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1752,(R Z5550 u36 36),Z1752,Z1752⟩,⟨(R Z2722 u21 21),Z6776,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3668,(R Z7703 u99 99),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1251,(R Z4712 u56 56),Z1251,Z1251⟩,⟨Z2117,Z5970,Z2117,Z2117⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6920 u6 6),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z698 74),Z3868,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1469 u21 21),(R Z4874 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2294 37),(R Z6148 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),(R Z7053 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z808,Z4172,Z808,Z808⟩,⟨(R u27 Z1560 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,(R Z6538 u104 104),Z2449,Z2449⟩,⟨Z3257,(R Z7299 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3540,Z7480,(R Z188 u66 66)⟩,⟨Z1137,(R Z4539 u56 56),Z1137,Z1137⟩,⟨(R u37 Z1885 37),(R Z5714 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6828,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3724,Z7732,(R u91 Z558 91)⟩,⟨(R u74 Z1345 74),(R Z4772 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2157 108),(R Z6043 u6 6),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2940 121),(R Z6941 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z3980 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1506,(R Z4903 u8 8),Z1506,Z1506⟩,⟨Z2341,Z6270,Z2341,Z2341⟩,⟨Z3167,(R Z7080 u71 71),Z3167,Z3167⟩⟩,⟨⟨Z825,Z4248,Z825,Z825⟩,⟨(R u91 Z1598 91),Z5181,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2480 108),(R Z6600 u99 99),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3283,Z7351,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z320,Z3589,Z7647,Z320⟩,⟨Z1183,Z4592,Z1183,Z1183⟩,⟨(R u101 Z1938 101),(R Z5772 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2802,(R Z6850 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z603 74),Z3762,Z7760,(R u74 Z603 74)⟩,⟨(R u91 Z1384 91),(R Z4802 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),(R (R Z6071 u6 6) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),(R Z6987 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z747,(R (R Z4035 u8 8) u56 56),Z747,Z747⟩,⟨Z1523,Z5070,Z1523,Z1523⟩,⟨Z2379,Z6341,Z2379,Z2379⟩,⟨Z3188,(R Z7127 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R u27 Z945 27),Z4328,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,(R Z5303 u56 56),Z1634,Z1634⟩,⟨Z2573,(R (R Z6713 u6 6) u71 71),Z2573,Z2573⟩,⟨Z3305,(R Z7374 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3353,(R Z7435 u99 99),(R u1 Z39 1)⟩,⟨(R u82 Z1029 82),Z4424,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5463,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2649 52),(R Z6742 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3637,Z7686,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1238,Z4664,Z1238,Z1238⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5853 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2854,(R (R Z6886 u6 6) u71 71),Z2854,Z2854⟩⟩,⟨⟨(R Z665 u69 69),Z3840,(R Z7806 u104 104),(R Z665 u69 69)⟩,⟨(R u91 Z1421 91),(R Z4857 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),(R Z6122 u71 71),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u52 Z3070 52),(R (R Z7014 u6 6) u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z787,Z4120,Z787,Z787⟩,⟨Z1545,Z5116,Z1545,Z1545⟩,⟨Z2430,(R Z6502 u104 104),Z2430,Z2430⟩,⟨Z3211,(R Z7160 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3449,(R Z7458 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),Z4492,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1763 u66 66),Z5601,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6784 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z512,Z3691,(R Z7709 u104 104),Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4728,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5998 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2918 57),(R (R Z6924 u6 6) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z702 74),Z3876,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1481 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2307 101),(R Z6159 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),(R (R Z7060 u71 71) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z812,Z4188,Z812,Z812⟩,⟨(R u27 Z1570 27),Z5159,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2458 u44 44),Z6552,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3262,Z7333,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3551,Z7488,(R Z193 u66 66)⟩,⟨Z1141,Z4552,Z1141,Z1141⟩,⟨(R u101 Z1890 101),Z5736,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,Z6834,Z2784,Z2784⟩⟩,⟨⟨Z582,Z3745,(R Z7738 u99 99),Z582⟩,⟨(R u74 Z1352 74),(R Z4777 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2161 74),(R Z6055 u6 6),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2945 121),(R Z6971 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z721,(R Z3995 u8 8),Z721,Z721⟩,⟨Z1510,(R (R Z5017 u36 36) u56 56),Z1510,Z1510⟩,⟨(R Z2350 u38 38),Z6302,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3174,(R (R Z7109 u71 71) u99 99),Z3174,Z3174⟩⟩,⟨⟨Z829,(R Z4276 u36 36),Z829,Z829⟩,⟨Z1617,Z5190,Z1617,Z1617⟩,⟨(R u57 Z2499 57),(R Z6612 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3291,Z7356,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3595,(R (R Z7652 u99 99) u104 104),(R Z324 u8 8)⟩,⟨Z1201,(R Z4608 u56 56),Z1201,Z1201⟩,⟨(R Z1957 u104 104),(R (R Z5779 u36 36) u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2806,(R Z6855 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3794,(R (R Z7770 u99 99) u104 104),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1389 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2255 108),(R Z6082 u6 6),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),(R (R Z6992 u6 6) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,(R Z4048 u8 8),Z757,Z757⟩,⟨Z1527,(R Z5078 u36 36),Z1527,Z1527⟩,⟨Z2388,Z6453,Z2388,Z2388⟩,⟨Z3195,(R Z7132 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z979 91),Z4344,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1642,(R Z5381 u36 36),Z1642,Z1642⟩,⟨(R u82 Z2585 82),(R Z6720 u6 6),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3309,Z7385,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3314,Z7396,(R u1 Z5 1)⟩,⟨(R u52 Z996 52),Z4360,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1650,Z5431,Z1650,Z1650⟩,⟨(R u52 Z2595 52),(R Z6726 u6 6),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z396,Z3603,(R Z7659 u99 99),Z396⟩,⟨(R (R Z1224 u8 8) u56 56),Z4628,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),(R Z5787 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2830 u56 56),(R Z6862 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z618,Z3813,(R Z7782 u99 99),Z618⟩,⟨Z1394,(R Z4836 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2260 108),(R Z6092 u6 6),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),(R Z6999 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4072,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1533,Z5085,Z1533,Z1533⟩,⟨Z2398,(R Z6459 u99 99),Z2398,Z2398⟩,⟨Z3200,(R (R Z7139 u71 71) u99 99),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,Z7443,(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4444,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5495 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6767,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u74 Z491 74),Z3645,Z7694,(R u74 Z491 74)⟩,⟨Z1244,Z4684,Z1244,Z1244⟩,⟨(R u57 Z2076 57),(R Z5869 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2887,(R (R (R Z6893 u6 6) u71 71) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z671,Z3860,(R Z7815 u104 104),Z671⟩,⟨(R u91 Z1426 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z6132 u71 71),Z2276,Z2276⟩,⟨(R Z3100 u116 116),(R Z7026 u6 6),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4144,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,Z5131,Z1550,Z1550⟩,⟨Z2435,Z6529,Z2435,Z2435⟩,⟨Z3234,(R Z7166 u71 71),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z175,Z3470,(R Z7465 u104 104),Z175⟩,⟨(R u85 Z1130 85),Z4512,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1791,(R Z5648 u56 56),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6791,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3708,Z7721,(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4757 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6029 u6 6) u71 71),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2931 121),(R Z6931 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z3883,Z707,Z707⟩,⟨Z1496,(R Z4892 u8 8),Z1496,Z1496⟩,⟨(R u101 Z2317 101),Z6252,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),(R Z7071 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z818,(R Z4216 u36 36),Z818,Z818⟩,⟨(R u91 Z1585 91),Z5171,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,(R (R Z6570 u99 99) u104 104),Z2465,Z2465⟩,⟨Z3268,Z7341,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z289,Z3569,Z7638,Z289⟩,⟨Z1167,(R Z4572 u36 36),Z1167,Z1167⟩,⟨(R u101 Z1896 101),(R Z5749 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2794,(R Z6840 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3752,(R Z7745 u104 104),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,(R Z6064 u6 6),Z2188,Z2188⟩,⟨(R u57 Z2950 57),(R Z6979 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z728,(R (R Z4012 u8 8) u36 36),Z728,Z728⟩,⟨Z1515,(R Z5053 u56 56),Z1515,Z1515⟩,⟨Z2367,(R Z6316 u99 99),Z2367,Z2367⟩,⟨Z3180,(R Z7118 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4296,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1626,Z5220,Z1626,Z1626⟩,⟨(R u52 Z2542 52),(R Z6626 u104 104),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3297,(R (R Z7362 u99 99) u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R Z7426 u104 104),(R u1 Z11 1)⟩,⟨(R u52 Z1009 52),(R Z4384 u36 36),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1654,Z5443,Z1654,Z1654⟩,⟨(R u52 Z2604 52),(R Z6732 u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3615,(R Z7665 u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1229,Z4644,Z1229,Z1229⟩,⟨(R u37 Z1972 37),(R Z5819 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2839,Z6873,Z2839,Z2839⟩⟩,⟨⟨Z640,Z3818,(R Z7788 u99 99),Z640⟩,⟨(R u27 Z1398 27),(R (R Z4845 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),(R Z6097 u6 6),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7004 u6 6) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4092,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1538,Z5091,Z1538,Z1538⟩,⟨Z2406,Z6473,Z2406,Z2406⟩,⟨Z3204,(R (R Z7144 u71 71) u99 99),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,Z7448,(R u65 Z116 65)⟩,⟨Z1095,Z4460,Z1095,Z1095⟩,⟨(R (R Z1735 u36 36) u38 38),Z5507,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2708 37),(R Z6771 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z501 74),Z3663,(R Z7699 u99 99),(R u74 Z501 74)⟩,⟨Z1248,Z4700,Z1248,Z1248⟩,⟨(R u121 Z2102 121),(R Z5958 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6899 u6 6) u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z687,Z3864,Z7836,Z687⟩,⟨(R u91 Z1430 91),(R Z4869 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),(R (R Z6140 u71 71) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),(R Z7034 u6 6),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,⟨(R u27 Z1554 27),Z5146,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,(R Z6533 u99 99),Z2443,Z2443⟩,⟨Z3246,Z7296,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z185,Z3530,Z7476,Z185⟩,⟨(R u82 Z1134 82),Z4528,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1879 37),(R Z5689 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2762,(R Z6820 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z554 91),Z3719,Z7726,(R u91 Z554 91)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4766 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2154 108),(R Z6038 u6 6),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2935 121),(R (R Z6937 u6 6) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z711,Z3891,Z711,Z711⟩,⟨Z1503,(R (R Z4900 u8 8) u56 56),Z1503,Z1503⟩,⟨Z2330,(R Z6260 u99 99),Z2330,Z2330⟩,⟨Z3160,(R Z7076 u71 71),Z3160,Z3160⟩⟩,⟨⟨Z822,Z4236,Z822,Z822⟩,⟨(R u91 Z1592 91),Z5177,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2473 108),(R Z6584 u99 99),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3276,(R Z7345 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3575,(R Z7643 u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1176 85),(R Z4585 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5767 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2798,Z6846,Z2798,Z2798⟩⟩,⟨⟨Z596,Z3758,Z7756,Z596⟩,⟨(R u91 Z1381 91),(R Z4798 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),(R (R Z6068 u6 6) u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2954 57),(R (R Z6983 u6 6) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z735,(R Z4028 u8 8),Z735,Z735⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨Z2376,Z6332,Z2376,Z2376⟩,⟨Z3184,(R Z7123 u71 71),Z3184,Z3184⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4312,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1630,(R Z5276 u36 36),Z1630,Z1630⟩,⟨(R u52 Z2553 52),Z6662,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3302,(R Z7369 u99 99),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z7432,(R u65 Z27 65)⟩,⟨Z1021,Z4412,Z1021,Z1021⟩,⟨Z1658,(R Z5460 u56 56),Z1658,Z1658⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6738 u71 71),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3632,Z7677,(R u1 Z424 1)⟩,⟨Z1235,(R Z4657 u56 56),Z1235,Z1235⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),Z5850,(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨Z2850,Z6881,Z2850,Z2850⟩⟩,⟨⟨Z647,Z3833,(R Z7795 u99 99),Z647⟩,⟨(R u27 Z1402 27),(R Z4853 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),(R Z6106 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7010 u6 6) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z781,(R Z4108 u56 56),Z781,Z781⟩,⟨Z1542,(R Z5105 u36 36),Z1542,Z1542⟩,⟨Z2418,Z6496,Z2418,Z2418⟩,⟨Z3208,(R (R Z7150 u71 71) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3441,(R (R Z7453 u99 99) u104 104),(R Z162 u8 8)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4476 u36 36),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1760 u66 66),Z5587,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u101 Z2729 101),Z6777,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3670,(R Z7704 u99 99),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1252,(R Z4716 u56 56),Z1252,Z1252⟩,⟨Z2122,Z5982,Z2122,Z2122⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6921 u6 6),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z699,Z3873,Z699,Z699⟩,⟨Z1470,(R (R Z4879 u8 8) u56 56),Z1470,Z1470⟩,⟨(R u37 Z2296 37),(R Z6150 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3123 57),(R Z7057 u71 71),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z809,(R Z4176 u56 56),Z809,Z809⟩,⟨(R u27 Z1564 27),(R Z5154 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R Z6540 u104 104),Z2450,Z2450⟩,⟨Z3258,Z7304,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3545,Z7481,(R Z189 u66 66)⟩,⟨(R u82 Z1138 82),(R Z4540 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1886 37),(R Z5716 u36 36),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6830 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3739,(R (R Z7733 u99 99) u104 104),Z560⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z4774 u8 8) u36 36),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6044 u6 6),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2941 121),(R Z6943 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z3984 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1507,Z4919,Z1507,Z1507⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3169,(R Z7081 u71 71),Z3169,Z3169⟩⟩,⟨⟨Z826,Z4252,Z826,Z826⟩,⟨Z1606,(R Z5183 u56 56),Z1606,Z1606⟩,⟨(R Z2485 u104 104),(R Z6606 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3285 u56 56),Z7352,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3591,Z7649,(R Z321 u8 8)⟩,⟨(R u85 Z1187 85),Z4596,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1939 101),(R Z5773 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R Z6851 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3763,Z7761,(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1385 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),(R (R Z6072 u6 6) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),(R Z6989 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,(R (R Z4036 u8 8) u56 56),Z751,Z751⟩,⟨Z1524,Z5071,Z1524,Z1524⟩,⟨Z2380,Z6344,Z2380,Z2380⟩,⟨Z3192,(R (R Z7128 u71 71) u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),(R Z4332 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5304,Z1635,Z1635⟩,⟨(R u82 Z2574 82),(R Z6715 u6 6),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3306,(R Z7375 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3359,(R Z7436 u104 104),Z88⟩,⟨Z1032,Z4428,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5469 u36 36) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2651 52),(R Z6743 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3639,(R Z7688 u99 99),(R u65 Z443 65)⟩,⟨Z1240,Z4668,Z1240,Z1240⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5857 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2855,(R (R Z6889 u6 6) u71 71),Z2855,Z2855⟩⟩,⟨⟨(R Z666 u69 69),Z3841,(R Z7807 u104 104),(R Z666 u69 69)⟩,⟨(R u91 Z1422 91),(R Z4858 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),(R Z6128 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3075 u44 44),(R (R Z7015 u6 6) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z789,Z4124,Z789,Z789⟩,⟨Z1546,Z5120,Z1546,Z1546⟩,⟨Z2431,(R Z6503 u104 104),Z2431,Z2431⟩,⟨Z3219,(R Z7161 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3452,(R Z7459 u99 99),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4496,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1786 u36 36),Z5606,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),(R Z6785 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3692,(R Z7710 u104 104),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4732,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6000 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2924 57),(R Z6926 u6 6),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z703 74),Z3879,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1482 85),(R Z4886 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2310 101),(R Z6162 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),(R Z7062 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,Z4192,Z813,Z813⟩,⟨(R u27 Z1571 27),Z5162,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u44 44),Z6558,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3263,(R Z7334 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3563,Z7633,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,(R Z4556 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z5737,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,Z6836,Z2790,Z2790⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3746,(R Z7739 u99 99),(R (R Z587 u10 10) u44 44)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4778 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u74 Z2162 74),(R Z6057 u6 6),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2946,(R Z6972 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z724,(R Z3996 u8 8),Z724,Z724⟩,⟨Z1511,(R Z5020 u36 36),Z1511,Z1511⟩,⟨(R Z2351 u38 38),Z6306,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3175,(R (R Z7110 u71 71) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u82 Z920 82),Z4280,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1618,Z5203,Z1618,Z1618⟩,⟨(R u121 Z2516 121),(R Z6618 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3292,Z7357,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z326,Z3596,(R Z7654 u99 99),Z326⟩,⟨Z1202,Z4612,Z1202,Z1202⟩,⟨Z1958,(R Z5782 u36 36),Z1958,Z1958⟩,⟨Z2817,(R Z6857 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z608,Z3799,(R (R Z7771 u99 99) u104 104),Z608⟩,⟨(R u91 Z1390 91),(R Z4826 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2256 108),(R Z6084 u6 6),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),(R (R Z6993 u6 6) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z760,Z4052,Z760,Z760⟩,⟨Z1528,Z5079,Z1528,Z1528⟩,⟨Z2389,Z6454,Z2389,Z2389⟩,⟨Z3196,(R Z7134 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z980 91),Z4348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,(R Z5399 u56 56),Z1644,Z1644⟩,⟨(R u82 Z2586 82),(R Z6721 u6 6),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3310,Z7386,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3315,Z7423,(R u1 Z7 1)⟩,⟨(R u52 Z999 52),Z4364,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1651,Z5432,Z1651,Z1651⟩,⟨(R u52 Z2597 52),(R Z6728 u6 6),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3604,(R Z7661 u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4632,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1969 37),(R Z5788 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),Z6869,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z621,Z3814,(R Z7784 u99 99),Z621⟩,⟨(R u27 Z1395 27),(R Z4838 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2261 108),(R Z6093 u6 6),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7000 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z773,Z4080,Z773,Z773⟩,⟨Z1534,Z5086,Z1534,Z1534⟩,⟨Z2401,(R Z6462 u104 104),Z2401,Z2401⟩,⟨Z3201,(R (R Z7140 u71 71) u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R Z7444 u99 99),(R u1 Z101 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4448,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1712,(R Z5504 u56 56),Z1712,Z1712⟩,⟨Z2700,Z6768,Z2700,Z2700⟩⟩,⟨⟨(R u74 Z495 74),Z3649,Z7695,(R u74 Z495 74)⟩,⟨Z1245,Z4688,Z1245,Z1245⟩,⟨(R u121 Z2093 121),(R Z5870 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R (R Z6895 u6 6) u71 71),Z2889,Z2889⟩⟩,⟨⟨Z674,Z3861,(R Z7816 u104 104),Z674⟩,⟨(R u91 Z1427 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),(R (R Z6134 u71 71) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3105,(R Z7028 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R Z801 u8 8),Z4148,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z5134 u56 56),Z1551,Z1551⟩,⟨Z2437,Z6530,Z2437,Z2437⟩,⟨Z3239,(R Z7170 u71 71),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z176,Z3472,(R Z7466 u104 104),Z176⟩,⟨(R u85 Z1131 85),(R Z4516 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z1859 108),Z5656,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,Z6792,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z3713,Z7722,(R u91 Z546 91)⟩,⟨Z1307,(R Z4762 u8 8),Z1307,Z1307⟩,⟨Z2148,(R (R Z6030 u6 6) u71 71),Z2148,Z2148⟩,⟨(R u121 Z2932 121),(R Z6934 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z708 74),Z3885,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1500,(R (R Z4894 u8 8) u56 56),Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6254,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R Z7072 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z819,Z4224,Z819,Z819⟩,⟨(R u91 Z1586 91),Z5172,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3270,Z7342,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z293,Z3570,Z7640,Z293⟩,⟨(R Z1169 u21 21),(R (R Z4576 u36 36) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1898 101),Z5750,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,Z6842,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z592 74),Z3754,(R Z7746 u104 104),(R u74 Z592 74)⟩,⟨(R u91 Z1378 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),(R (R Z6065 u6 6) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2951 57),(R Z6980 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z729,(R Z4016 u8 8),Z729,Z729⟩,⟨Z1516,Z5057,Z1516,Z1516⟩,⟨Z2368,(R Z6318 u104 104),Z2368,Z2368⟩,⟨Z3181,(R (R Z7119 u71 71) u99 99),Z3181,Z3181⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z4300 u56 56),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1627,Z5263,Z1627,Z1627⟩,⟨(R u52 Z2544 52),(R Z6628 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3298,(R Z7365 u99 99),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,Z7428,(R u1 Z16 1)⟩,⟨(R Z1010 u18 18),Z4388,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1655,Z5447,Z1655,Z1655⟩,⟨Z2606,(R Z6733 u71 71),Z2606,Z2606⟩⟩,⟨⟨(R Z405 u104 104),Z3616,(R Z7666 u104 104),(R Z405 u104 104)⟩,⟨Z1232,Z4648,Z1232,Z1232⟩,⟨(R u37 Z1973 37),Z5829,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2840,Z6875,Z2840,Z2840⟩⟩,⟨⟨Z642,Z3823,(R Z7789 u99 99),Z642⟩,⟨(R u27 Z1399 27),(R Z4847 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),(R Z6098 u6 6),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7006 u6 6) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4096,Z777,Z777⟩,⟨Z1539,(R Z5092 u36 36),Z1539,Z1539⟩,⟨Z2411,Z6474,Z2411,Z2411⟩,⟨Z3205,(R (R Z7146 u71 71) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,Z7450,(R u65 Z117 65)⟩,⟨Z1110,Z4464,Z1110,Z1110⟩,⟨(R Z1737 u38 38),Z5508,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2712 37),Z6773,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z504 74),Z3665,(R Z7700 u99 99),(R u74 Z504 74)⟩,⟨Z1249,Z4704,Z1249,Z1249⟩,⟨(R u121 Z2106 121),(R Z5960 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z6900 u6 6) u71 71),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z694 u10 10),Z3866,Z7841,(R Z694 u10 10)⟩,⟨Z1447,(R Z4871 u8 8),Z1447,Z1447⟩,⟨(R u37 Z2290 37),(R Z6145 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R Z7035 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z806,Z4164,Z806,Z806⟩,⟨(R u27 Z1558 27),(R Z5151 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2444,(R Z6535 u99 99),Z2444,Z2444⟩,⟨Z3247,Z7297,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z186,Z3538,Z7477,Z186⟩,⟨Z1135,Z4532,Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z5691,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R Z6821 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z555 91),Z3721,Z7730,(R u91 Z555 91)⟩,⟨(R (R Z1332 u10 10) u18 18),(R Z4769 u8 8),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u108 Z2155 108),(R Z6041 u6 6),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2936 121),(R (R Z6938 u6 6) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z712,(R Z3934 u36 36),Z712,Z712⟩,⟨Z1504,(R Z4901 u8 8),Z1504,Z1504⟩,⟨Z2332,(R Z6262 u104 104),Z2332,Z2332⟩,⟨Z3161,(R Z7077 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z823,(R Z4240 u56 56),Z823,Z823⟩,⟨(R u91 Z1596 91),(R Z5179 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2474 108),(R Z6592 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3277,Z7348,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3578,(R Z7644 u104 104),(R Z297 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4587 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1936 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2800,Z6847,Z2800,Z2800⟩⟩,⟨⟨(R u108 Z600 108),Z3759,Z7757,(R u108 Z600 108)⟩,⟨(R u91 Z1382 91),(R Z4800 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2222 u99 99),(R (R Z6069 u6 6) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2955 57),(R (R Z6984 u6 6) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z738,(R Z4032 u8 8),Z738,Z738⟩,⟨Z1520,Z5067,Z1520,Z1520⟩,⟨Z2377,Z6338,Z2377,Z2377⟩,⟨Z3186,(R Z7125 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z936,Z4320,Z936,Z936⟩,⟨Z1631,Z5280,Z1631,Z1631⟩,⟨(R u52 Z2555 52),Z6702,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3303,(R Z7371 u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,Z7433,(R u65 Z32 65)⟩,⟨(R u82 Z1026 82),Z4416,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6739 u71 71) u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3633,Z7680,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1236,(R Z4659 u56 56),Z1236,Z1236⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5851,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2852,Z6882,Z2852,Z2852⟩⟩,⟨⟨Z656,Z3835,(R Z7803 u104 104),Z656⟩,⟨(R u27 Z1403 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),(R Z6110 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,(R (R Z7011 u6 6) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z783,Z4112,Z783,Z783⟩,⟨Z1543,Z5107,Z1543,Z1543⟩,⟨Z2427,(R Z6497 u99 99),Z2427,Z2427⟩,⟨Z3209,(R (R Z7151 u71 71) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3443,(R Z7455 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),Z4484,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1761 u66 66),Z5591,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u101 Z2732 101),Z6778,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3689,(R Z7706 u104 104),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1253,(R Z4720 u56 56),Z1253,Z1253⟩,⟨Z2134,(R Z5993 u99 99),Z2134,Z2134⟩,⟨(R u57 Z2915 57),(R Z6922 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z700,Z3874,Z700,Z700⟩,⟨(R Z1473 u21 21),(R Z4883 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2299,(R Z6157 u71 71),Z2299,Z2299⟩,⟨Z3129,(R Z7058 u71 71),Z3129,Z3129⟩⟩,⟨⟨Z810,Z4180,Z810,Z810⟩,⟨(R u27 Z1565 27),(R Z5155 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,Z6545,Z2451,Z2451⟩,⟨Z3259,Z7305,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3546,Z7482,(R Z190 u66 66)⟩,⟨(R u82 Z1139 82),Z4544,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5734 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6831 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3742,(R Z7735 u99 99),Z565⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4775 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6053 u6 6),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2942 121),(R Z6944 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z3988 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1508,(R Z4962 u56 56),Z1508,Z1508⟩,⟨Z2345,Z6282,Z2345,Z2345⟩,⟨Z3172,(R Z7107 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z827,Z4256,Z827,Z827⟩,⟨Z1608,(R Z5187 u56 56),Z1608,Z1608⟩,⟨(R u57 Z2490 57),(R Z6608 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3288 u56 56),(R Z7353 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3593,Z7650,(R Z322 u8 8)⟩,⟨(R u85 Z1189 85),Z4600,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1940 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z6853 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z605 74),Z3764,Z7766,(R u74 Z605 74)⟩,⟨(R u91 Z1387 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),(R Z6078 u6 6),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),(R Z6990 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,(R Z4040 u8 8),Z753,Z753⟩,⟨Z1525,Z5072,Z1525,Z1525⟩,⟨Z2381,Z6450,Z2381,Z2381⟩,⟨Z3193,(R (R Z7129 u71 71) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),Z4336,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z5305,Z1640,Z1640⟩,⟨(R u82 Z2577 82),(R Z6716 u6 6),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3307,(R Z7376 u104 104),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3382,Z7439,(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),(R Z4432 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5472 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2656 52),(R Z6745 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,(R Z7689 u104 104),(R u65 Z447 65)⟩,⟨Z1241,Z4672,Z1241,Z1241⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5858 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2856,(R (R Z6890 u6 6) u71 71),Z2856,Z2856⟩⟩,⟨⟨(R Z668 u69 69),Z3854,(R Z7809 u104 104),(R Z668 u69 69)⟩,⟨(R u91 Z1423 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),(R Z6129 u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3090 108),(R Z7022 u6 6),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z790,Z4128,Z790,Z790⟩,⟨Z1547,Z5125,Z1547,Z1547⟩,⟨Z2432,(R Z6504 u104 104),Z2432,Z2432⟩,⟨Z3225,(R Z7162 u71 71),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z172,Z3456,(R Z7460 u99 99),Z172⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4500 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R Z1787 u36 36),(R Z5616 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z6787,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3694,(R Z7711 u104 104),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4747 u8 8) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6006,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2928 57),(R Z6927 u6 6),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 Z704 74),Z3880,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1483,(R Z4887 u8 8),Z1483,Z1483⟩,⟨(R u101 Z2311 101),(R Z6166 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R Z7065 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z815,Z4196,Z815,Z815⟩,⟨(R u27 Z1572 27),Z5165,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2461 u44 44),Z6560,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3264,(R Z7335 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3564,(R Z7634 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1154,(R Z4560 u36 36),Z1154,Z1154⟩,⟨(R u101 Z1892 101),Z5740,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2791,Z6837,Z2791,Z2791⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3747,(R Z7740 u99 99),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),(R Z4779 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2163 74),(R Z6058 u6 6),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2947 57),(R (R Z6973 u6 6) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z725,(R Z4000 u8 8),Z725,Z725⟩,⟨Z1512,(R Z5032 u56 56),Z1512,Z1512⟩,⟨(R Z2353 u38 38),Z6308,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3176,(R Z7112 u71 71),Z3176,Z3176⟩⟩,⟨⟨(R u82 Z922 82),Z4284,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1620,Z5215,Z1620,Z1620⟩,⟨(R u121 Z2519 121),(R Z6620 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,Z7359,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z390,Z3598,(R Z7655 u99 99),Z390⟩,⟨Z1203,Z4616,Z1203,Z1203⟩,⟨(R u37 Z1959 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R Z6858 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u108 Z609 108),Z3805,(R (R Z7773 u99 99) u104 104),(R u108 Z609 108)⟩,⟨(R u91 Z1391 91),(R Z4827 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),(R Z6089 u6 6),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),(R Z6995 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,Z4056,Z763,Z763⟩,⟨Z1529,Z5080,Z1529,Z1529⟩,⟨Z2392,Z6455,Z2392,Z2392⟩,⟨Z3197,(R Z7135 u71 71),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z982 91),Z4352,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1646,(R Z5404 u56 56),Z1646,Z1646⟩,⟨(R u82 Z2587 82),(R (R Z6722 u6 6) u99 99),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3311,Z7389,Z3311,Z3311⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40294 ok40294)
