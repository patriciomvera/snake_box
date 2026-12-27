import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s24522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144037462198173792) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 8707854069482969071624) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862871) (lf 1071971067906097194) (lf 140202833862871) (lf 140202833862871)) (lf 139104127525053)) (node (node (lf 1450121) (lf 98415417835528) (lf 1450121) (lf 1450121)) (node (lf 12953526453) (lf 8781496932788888633356) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 9445795924111591833670) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178765)) (node (node (lf 981886983952621714) (lf 1071960077420576828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 70922862567457) (lf 9445624759837960749076) (lf 70922862567457) (lf 70922862567457)) (lf 69826438291503) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 8117261021547782684680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510330785941) (lf 846764697855688736) (lf 121510330785941) (lf 121510330785941)) (lf 2056371) (lf 7084387480700872769566))) (node (node (node (lf 2483101701) (lf 8855446060660679245876) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833321) (lf 7674512144379207122956) (lf 132503030833321) (lf 132503030833321)) (node (lf 8657838175) (lf 8707854091473201627184) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106334)) (node (node (lf 7748434236364146507923) (lf 891811141905858572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065261234) (lf 8707854071681992327180) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66528037642343) (lf 9445804936808404729936) (lf 66528037642343) (lf 66528037642343)) (lf 3195179)) (node (node (lf 6241624097) (lf 135803645526096) (lf 6241624097) (lf 6241624097)) (node (lf 1867988) (lf 720660609754202138) (lf 1867988) (lf 1867988)) (lf 1144046262788341934) (lf 1080987063388209219)) (node (node (lf 8412526040113556504708) (lf 6936714436824497684488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8120885333) (lf 990879885931806752) (lf 8120885333) (lf 8120885333)) (lf 16443547829) (lf 8855247895680004816936))) (node (node (node (lf 1122439) (lf 9372081002112122585152) (lf 1122439) (lf 1122439)) (node (lf 103916265447589) (lf 720652909012058124) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345490653) (lf 8191291220809935880252) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590897)) (node (node (lf 7822230218758660702340) (lf 936847139119169562) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139101174472891) (lf 6936696429023057936404) (lf 139101174472891) (lf 139101174472891)) (lf 1925227) (lf 3277117)) (node (node (lf 14966579355) (lf 5903588682303826657288) (lf 14966579355) (lf 14966579355)) (node (lf 7047012361) (lf 8117459189826991996954) (lf 7047012361) (lf 7047012361)) (lf 70926084186161) (lf 1008900884732313624)) (node (node (lf 97318121824421) (lf 1152996279987814408) (lf 97318121824421) (lf 97318121824421)) (node (lf 6241869851) (lf 8117360116132747804708) (lf 6241869851) (lf 6241869851)) (lf 8389615675) (lf 8855464068462118993960))) (node (node (node (lf 106507) (lf 8855473108646722584676) (lf 106507) (lf 106507)) (node (lf 2023609) (lf 990868890009813004) (lf 2023609) (lf 2023609)) (node (lf 15772459235) (lf 936857581124190278) (lf 15772459235) (lf 15772459235)) (lf 141304224751809)) (node (node (lf 84122774184073) (lf 98418102239274) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 81370840121364) (lf 4228341791) (lf 4228341791)) (lf 132507057873125) (lf 3514795)) (node (node (lf 15100813465) (lf 666607514460258312) (lf 15100813465) (lf 15100813465)) (node (lf 7449862223) (lf 738678306798600224) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837136) (lf 8855401009271242670104)) (node (node (lf 130304007577741) (lf 9445579717244617195528) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709890978005) (lf 1071946878650482724) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366109) (lf 1080962878159061044)))) (node (node (node (node (lf 548899) (lf 1135039059036438640) (lf 548899) (lf 548899)) (node (lf 62125695688745) (lf 9445732839631948070920) (lf 62125695688745) (lf 62125695688745)) (node (lf 140202699579551) (lf 846773493948710960) (lf 140202699579551) (lf 140202699579551)) (lf 9335178535360133824700)) (node (node (lf 1712305) (lf 846775145363636232) (lf 1712305) (lf 1712305)) (node (lf 12953526441) (lf 891789699013197836) (lf 12953526441) (lf 12953526441)) (node (lf 108203214782563847118569510) (lf 8707854109065387671632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3293453)) (node (node (lf 6241394715) (lf 999907980940656710) (lf 6241394715) (lf 6241394715)) (node (lf 106115691421857) (lf 8707800032884510294036) (lf 106115691421857) (lf 106115691421857)) (lf 110621361578709332567638062) (lf 3187075)) (node (node (lf 99517413499043) (lf 720650709988802568) (lf 99517413499043) (lf 99517413499043)) (node (lf 134705007206549) (lf 8191246169420499304480) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056518695862450) (lf 810742502201393192))) (node (node (node (lf 9463472261) (lf 8855301948771138011194) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 8781316788803793485836) (lf 16174686377) (lf 16174686377)) (node (lf 70925010329633) (lf 1062946276331290672) (lf 70925010329633) (lf 70925010329633)) (lf 9408965512754617893054)) (node (node (lf 3556974613) (lf 98415686778892) (lf 3556974613) (lf 3556974613)) (node (lf 35738222026805) (lf 8781650055176219508748) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500754985) (lf 1071977664976060508) (lf 66527500754985) (lf 66527500754985)) (lf 3178801)) (node (node (lf 6241624077) (lf 1153035865829670992) (lf 6241624077) (lf 6241624077)) (node (lf 15302557828) (lf 738675008263716890) (lf 15302557828) (lf 15302557828)) (lf 70926084202605) (lf 774711505085333528)) (node (node (lf 15503532199) (lf 738665112659066888) (lf 15503532199) (lf 15503532199)) (node (lf 712729) (lf 999887085186564128) (lf 712729) (lf 712729)) (lf 974951) (lf 8265006128515753967656))) (node (node (node (lf 1368199) (lf 8855446079352376918102) (lf 1368199) (lf 1368199)) (node (lf 103915996881045) (lf 7674566187574735667212) (lf 103915996881045) (lf 103915996881045)) (node (lf 141302345474257) (lf 8191345264005464424508) (lf 141302345474257) (lf 141302345474257)) (lf 70926889525313)) (node (node (lf 14429659287) (lf 936847139521822752) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 8191075026037589147668) (lf 139101174472885) (lf 139101174472885)) (lf 8255266859) (lf 3162443)) (node (node (lf 1318945) (lf 6936606350433440595976) (lf 1318945) (lf 1318945)) (node (lf 860169) (lf 8781541976481743814682) (lf 860169) (lf 860169)) (lf 62129454063665) (lf 1116987275789402136)) (node (node (lf 828759099802173604) (lf 8117360100739585015816) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16846135515) (lf 7674737337554715590692) (lf 16846135515) (lf 16846135515)) (lf 16980599003) (lf 9150666016837537234984))) (node (node (node (lf 147335430619140) (lf 9150666050922397696102) (lf 147335430619140) (lf 147335430619140)) (node (lf 1564839) (lf 7305703363693911605260) (lf 1564839) (lf 1564839)) (node (lf 15772442787) (lf 8191345269503022563398) (lf 15772442787) (lf 15772442787)) (lf 9482770506747171700928)) (node (node (lf 720660063086346376) (lf 135803645329450) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953575583) (lf 792714905257377812) (lf 12953575583) (lf 12953575583)) (lf 130307900350637) (lf 3457383)) (node (node (lf 1335331) (lf 7674512142180183867400) (lf 1335331) (lf 1335331)) (node (lf 1513271053890756686) (lf 87967909888032) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1153054011597390000) (lf 9150593950447406153752)) (node (node (lf 130304812884109) (lf 891787499989942280) (lf 130304812884109) (lf 130304812884109)) (node (lf 1135030266232520916) (lf 990888681219162154) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224768221) (lf 1080966176693944378)))) (node (node (node (node (lf 1335429) (lf 8486529190285791756334) (lf 1335429) (lf 1335429)) (node (lf 1369155863667154990) (lf 8781713103371979554824) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1144037465621446814) (lf 8117504237917893689392) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023595583)) (node (node (lf 11879587977) (lf 1112503466297262088) (lf 11879587977) (lf 11879587977)) (node (lf 16711622825) (lf 8117504218126684389388) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846534) (lf 8707863116264642429008) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211553)) (node (node (lf 4093861901) (lf 1112518863621029958) (lf 4093861901) (lf 4093861901)) (node (lf 141300197728417) (lf 1062930883168501780) (lf 141300197728417) (lf 141300197728417)) (lf 132507192058031) (lf 3359103)) (node (node (lf 125906229469349) (lf 7674566185375712411656) (lf 125906229469349) (lf 125906229469349)) (node (lf 6376054855) (lf 9445624766435030515744) (lf 6376054855) (lf 6376054855)) (lf 16980582645) (lf 1008900885806055464))) (node (node (node (lf 10000375941) (lf 9150593972437638709312) (lf 10000375941) (lf 10000375941)) (node (lf 1482931) (lf 6493947545257412608012) (lf 1482931) (lf 1482931)) (node (lf 70925010313297) (lf 7674737350748855124028) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377)) (node (node (lf 117108257235091) (lf 891811142442729492) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570860085) (lf 1152998479011577868) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454227497) (lf 1153043558988316766) (lf 62129454227497) (lf 62129454227497)) (lf 3326257)) (node (node (lf 10805829787) (lf 130849266532403) (lf 10805829787) (lf 10805829787)) (node (lf 14362927238) (lf 7674638252865355120666) (lf 14362927238) (lf 14362927238)) (lf 62129856913457) (lf 7895963151853741735960)) (node (node (lf 15503581351) (lf 792708304429465608) (lf 15503581351) (lf 15503581351)) (node (lf 696345) (lf 1062937480238268448) (lf 696345) (lf 696345)) (lf 2023639) (lf 9371810772940340330536))) (node (node (node (lf 1122313) (lf 8855464099248444571744) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 8781370831999322030092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1153045214564942032) (lf 8707863105269526151228) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926620958785)) (node (node (lf 7895918115861830975622) (lf 98417028956192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298023808194401697964) (lf 9445453623052120358932) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16040943843) (lf 3178833)) (node (node (lf 35736342749209) (lf 8190984947447971807240) (lf 35736342749209) (lf 35736342749209)) (node (lf 12175328519692063621130) (lf 936833391868379162) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 132507192107185) (lf 7084387477402337886232)) (node (node (lf 828759099802157192) (lf 9445525674049088651272) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14967070875) (lf 8117504231320823922724) (lf 14967070875) (lf 14967070875)) (lf 17114816699) (lf 9372080988917983051816))) (node (node (node (lf 1433759) (lf 9372081032898448162936) (lf 1433759) (lf 1433759)) (node (lf 2023591) (lf 792710507210866700) (lf 2023591) (lf 2023591)) (node (lf 13134604255219359170596) (lf 999907975907491910) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195139)) (node (node (lf 828750302635262088) (lf 936847140595564592) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325179) (lf 846758100785922068) (lf 17114325179) (lf 17114325179)) (lf 139104127590573) (lf 3260781)) (node (node (lf 11208532131) (lf 8707529810309797806088) (lf 11208532131) (lf 11208532131)) (node (lf 14698586323) (lf 8191147090228696973344) (lf 14698586323) (lf 14698586323)) (lf 2007267) (lf 8855473066865280729112)) (node (node (lf 1062952877965025420) (lf 8117504215927661133832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 138553499295956) (lf 990900775847247914) (lf 138553499295956) (lf 138553499295956)) (lf 141304224719085) (lf 1135012670757371968)))) (node (node (node (node (lf 89070240841860) (lf 7822284277342989189172) (lf 89070240841860) (lf 89070240841860)) (node (lf 12953460911) (lf 5903624713299868942348) (lf 12953460911) (lf 12953460911)) (node (lf 53332690051153) (lf 8781587024572645507120) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887647)) (node (node (lf 10403094675) (lf 135798813687816) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 8781587004781436207116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243941) (lf 1071971067906293840) (lf 62129454243941) (lf 62129454243941)) (lf 3227941)) (node (node (lf 4093911061) (lf 1112510068198965328) (lf 4093911061) (lf 4093911061)) (node (lf 9445602264933327044768) (lf 7305631313796454940698) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203773452463) (lf 756688304778575896)) (node (node (lf 6641602578041397330052) (lf 8707583853505326350344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1108007568553951382) (lf 8707800039481580060704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549861) (lf 1116987276863143976))) (node (node (node (lf 1220741) (lf 9298239982621621616704) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 8117261023746805940236) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 8707755018878469062716) (lf 6510223393) (lf 6510223393)) (lf 70927023808577)) (node (node (lf 117110136316053) (lf 135799618994196) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140541) (lf 7674539170375017906196) (lf 8389140541) (lf 8389140541)) (lf 8121098345) (lf 3473719)) (node (node (lf 12819112095) (lf 140754065293416) (lf 12819112095) (lf 12819112095)) (node (lf 7047094343) (lf 8117414153830718210074) (lf 7047094343) (lf 7047094343)) (lf 70926084186217) (lf 9150341748868272947224)) (node (node (lf 26940786647049) (lf 990866690986557448) (lf 26940786647049) (lf 26940786647049)) (node (lf 8120967193) (lf 936838887815594020) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284664) (lf 9150593959243499175976))) (node (node (node (lf 92919001325703) (lf 9372026976508780085344) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515699) (lf 7674584201973245181964) (lf 1515699) (lf 1515699)) (node (lf 1153045214564843680) (lf 1153024867290644540) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304359002353)) (node (node (lf 1677893641) (lf 936847139790258212) (lf 1677893641) (lf 1677893641)) (node (lf 1135012671898681516) (lf 738671709728833556) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 68727060930661) (lf 3277149)) (node (node (lf 12953329823) (lf 9445363544462503018504) (lf 12953329823) (lf 12953329823)) (node (lf 6376005711) (lf 990876587396923418) (lf 6376005711) (lf 6376005711)) (lf 141303419347153) (lf 8855301930079440338968)) (node (node (lf 103915728511141) (lf 8191201120230085984264) (lf 103915728511141) (lf 103915728511141)) (node (lf 1810525) (lf 9445669804630327558180) (lf 1810525) (lf 1810525)) (lf 68727732019293) (lf 1080959579624177710))) (node (node (node (lf 1319053) (lf 806229004821676040) (lf 1319053) (lf 1319053)) (node (lf 8120639541) (lf 7674692288364302270476) (lf 8120639541) (lf 8120639541)) (node (lf 16443613413) (lf 1062958370959196230) (lf 16443613413) (lf 16443613413)) (lf 3326211)) (node (node (lf 102265185853586) (lf 1112497972228702268) (lf 102265185853586) (lf 102265185853586)) (node (lf 9371810785588751483038) (lf 8191246162823429537812) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1135037413930598572) (lf 3211631)) (node (node (lf 1351717) (lf 6493947543058389352456) (lf 1351717) (lf 1351717)) (node (lf 981902380739747986) (lf 7305757417884556427296) (lf 981902380739747986) (lf 981902380739747986)) (lf 2023651) (lf 9372026936926361485336)) (node (node (lf 61026184060971) (lf 8781587002582412951560) (lf 61026184060971) (lf 61026184060971)) (node (lf 105784551419033653416149022) (lf 1071965570347876394) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224522429) (lf 1008923975818674262))))) (node (node (node (node (node (lf 286725) (lf 1080989266438127716) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 8781641045777941495816) (lf 16040583343) (lf 16040583343)) (node (lf 123710025162911) (lf 1153035862406725674) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131228)) (node (node (lf 1712265) (lf 135798813179912) (lf 1712265) (lf 1712265)) (node (lf 12416622761) (lf 7674737324360576057356) (lf 12416622761) (lf 12416622761)) (node (lf 1892455) (lf 9445804931310846591046) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 2214813717) (lf 936857586157355078) (lf 2214813717) (lf 2214813717)) (node (lf 35737953509409) (lf 8117504222524730900500) (lf 35737953509409) (lf 35737953509409)) (lf 110621361578709332567834702) (lf 3252619)) (node (node (lf 10773348927599102173188) (lf 8191047997842755108872) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14295916693) (lf 8781496943784004911136) (lf 14295916693) (lf 14295916693)) (lf 1859795) (lf 8855301933377975222302))) (node (node (node (lf 1409392645) (lf 9150666023434607001652) (lf 1409392645) (lf 1409392645)) (node (lf 12953460909) (lf 8117234002149041668108) (lf 12953460909) (lf 12953460909)) (node (lf 6510338081) (lf 8781641067768174051376) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106302)) (node (node (lf 1220629) (lf 936847138179645452) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450842) (lf 8781641047976964751372) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7584161895) (lf 999920070535397468) (lf 7584161895) (lf 7584161895)) (lf 3244331)) (node (node (lf 4093812749) (lf 1062963873282097232) (lf 4093812749) (lf 4093812749)) (node (lf 1736836) (lf 8781370839695903424538) (lf 1736836) (lf 1736836)) (lf 1144045712696983726) (lf 1144046255204073539)) (node (node (lf 8412526040113757855876) (lf 7305649318299359805448) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 794711) (lf 8707854082677108604960) (lf 794711) (lf 794711)) (lf 16443416757) (lf 7084387486198430908456))) (node (node (node (lf 10134560903) (lf 8855446078252865290324) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447573) (lf 6493974566855176880140) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025212065) (lf 936852083566051388) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590881)) (node (node (lf 954862087049461892) (lf 1112503467505221658) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399665325) (lf 7305631310497920057364) (lf 103916399665325) (lf 103916399665325)) (lf 7449976939) (lf 3350935)) (node (node (lf 14966579351) (lf 6051162634893771505672) (lf 14966579351) (lf 14966579351)) (node (lf 860241) (lf 8191246166121964421146) (lf 860241) (lf 860241)) (lf 62129722499121) (lf 1026915283241828376)) (node (node (lf 101716705222821) (lf 6936768480020026228744) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376087579) (lf 792723701350400036) (lf 6376087579) (lf 6376087579)) (lf 8523833403) (lf 9150611973642008690728))) (node (node (node (lf 221195) (lf 9150621013826612281444) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 76972793610252) (lf 1564851) (lf 1564851)) (node (lf 15369789603) (lf 8707800060372300988486) (lf 15369789603) (lf 15369789603)) (lf 141304224555201)) (node (node (lf 101715631349909) (lf 103366105989162) (lf 101715631349909) (lf 101715631349909)) (node (lf 8523341855) (lf 1062930883167993876) (lf 8523341855) (lf 8523341855)) (lf 139104396091627) (lf 3391845)) (node (node (lf 123708011454617) (lf 6493920521460625080328) (lf 123708011454617) (lf 123708011454617)) (node (lf 1712209) (lf 792721498568998944) (lf 1712209) (lf 1712209)) (lf 1085498367919390896) (lf 9150548914451132366872)) (node (node (lf 103915460010125) (lf 7674737322161552801800) (lf 103915460010125) (lf 103915460010125)) (node (lf 139103322218715) (lf 1153011673151111204) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093) (lf 1135006073687605300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046258291196016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446959) (lf 1062924286098735112) (lf 62126769446959) (lf 62126769446959)) (node (lf 1144037465621479638) (lf 7674737344151785357360) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087)) (node (node (lf 10805682313) (lf 891811141637423112) (lf 10805682313) (lf 10805682313)) (node (lf 12953526425) (lf 8707754992490189996044) (lf 12953526425) (lf 12953526425)) (node (lf 131407143526599) (lf 8781641085360360095824) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 1812111373) (lf 108863664488518) (lf 1812111373) (lf 1812111373)) (node (lf 106115557171377) (lf 8781587009179482718228) (lf 106115557171377) (lf 106115557171377)) (lf 110621361578709332299202606) (lf 3219847)) (node (node (lf 125905692565667) (lf 6493974564656153624584) (lf 125905692565667) (lf 125905692565667)) (node (lf 16443416725) (lf 891800694129475616) (lf 16443416725) (lf 16443416725)) (lf 8121131061) (lf 837764099965665320))) (node (node (node (lf 10000343173) (lf 8855446063959214129210) (lf 10000343173) (lf 10000343173)) (node (lf 16174817457) (lf 9445399575458545303564) (lf 16174817457) (lf 16174817457)) (node (lf 6510321745) (lf 1071953475720249392) (lf 6510321745) (lf 6510321745)) (lf 2105473)) (node (node (lf 5704458261) (lf 135799082123276) (lf 5704458261) (lf 5704458261)) (node (lf 4362575931) (lf 9445732841830971326476) (lf 4362575931) (lf 4362575931)) (node (lf 7047274537) (lf 1153042459476688988) (lf 7047274537) (lf 7047274537)) (lf 3211569)) (node (node (lf 10478164998020239933460) (lf 120958292394076) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1630279) (lf 891797393312661530) (lf 1630279) (lf 1630279)) (lf 62129856946257) (lf 6641584554839210524696)) (node (node (lf 11745419427) (lf 8707601867903835865096) (lf 11745419427) (lf 11745419427)) (node (lf 8120967253) (lf 8707863089876363362336) (lf 8120967253) (lf 8120967253)) (lf 2040055) (lf 8855301938875533361192))) (node (node (node (lf 1630343) (lf 9150593984532266614870) (lf 1630343) (lf 1630343)) (node (lf 134702859460773) (lf 8117288045344570212364) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890896033) (lf 990895279094595644) (lf 123709890896033) (lf 123709890896033)) (lf 70926889394241)) (node (node (lf 14429642899) (lf 1112503467907874848) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 720657311219318804) (lf 139101174472877) (lf 139101174472877)) (lf 16040960235) (lf 3195211)) (node (node (lf 2214846489) (lf 7305541231908302716936) (lf 2214846489) (lf 2214846489)) (node (lf 876623) (lf 9445624763136495632410) (lf 876623) (lf 876623)) (lf 70926083956785) (lf 1135001674298916888)) (node (node (lf 792726454291169416) (lf 8191147077034557440008) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832853147) (lf 8117459195324550135844) (lf 14832853147) (lf 14832853147)) (lf 16980598971) (lf 9298239969427482083368))) (node (node (node (lf 11543879812) (lf 9298276037806919712880) (lf 11543879812) (lf 11543879812)) (node (lf 1564823) (lf 7674638245168773726220) (lf 1564823) (lf 1564823)) (node (lf 1053968771944571042) (lf 990900776652734534) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506746634698944)) (node (node (lf 828750302635278484) (lf 12013338666) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 17114341567) (lf 7305757411287486660628) (lf 17114341567) (lf 17114341567)) (lf 139104127639725) (lf 3178861)) (node (node (lf 2885984291) (lf 8117233999950018412552) (lf 2885984291) (lf 2885984291)) (node (lf 16175079633) (lf 1062937480237760544) (lf 16175079633) (lf 16175079633)) (lf 1007733) (lf 8486529178191163850776)) (node (node (lf 846773498580074636) (lf 8707754990291166740488) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123160135155924) (lf 891816085010481194) (lf 123160135155924) (lf 123160135155924)) (lf 139105067180253) (lf 1135009372222488634)))) (node (node (node (node (lf 1204359) (lf 9150611976940543574062) (lf 1204359) (lf 1204359)) (node (lf 1369155863667154984) (lf 9445795890026731372552) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1144036915530088606) (lf 8191291214212866113584) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 115457138711704186634747966)) (node (node (lf 936845490254872712) (lf 990890333439754248) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 16711622809) (lf 8191291194421656813580) (lf 16711622809) (lf 16711622809)) (node (lf 1108016365720846502) (lf 8781650092559614853200) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293473)) (node (node (lf 6241345549) (lf 1071965574978715718) (lf 6241345549) (lf 6241345549)) (node (lf 7121298999747529801888) (lf 1071938082557460500) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203907735727) (lf 3383707)) (node (node (lf 125905424130181) (lf 8117288043145546956808) (lf 125905424130181) (lf 125905424130181)) (node (lf 122609976631495) (lf 8117504229121800667168) (lf 122609976631495) (lf 122609976631495)) (lf 16712114405) (lf 1026915284315570216))) (node (node (node (lf 11074117765) (lf 9298167925027583557696) (lf 11074117765) (lf 11074117765)) (node (lf 1532083) (lf 6936669403027247153164) (lf 1532083) (lf 1532083)) (node (lf 53332555735073) (lf 8117459208518689669180) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841345)) (node (node (lf 117110136283283) (lf 936847138716516372) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107771) (lf 8781713105571002810380) (lf 8389107771) (lf 8389107771)) (lf 8121032805) (lf 3375413)) (node (node (lf 105014166282395) (lf 130853897093224) (lf 105014166282395) (lf 105014166282395)) (node (lf 15436669062) (lf 8117360110635189665818) (lf 15436669062) (lf 15436669062)) (lf 70926084202577) (lf 8264898033328603856920)) (node (node (lf 8486285992611741450374) (lf 846751500763217928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8120868889) (lf 1071944679627227168) (lf 8120868889) (lf 8120868889)) (lf 8658034793) (lf 8855392010868080934952))) (node (node (node (lf 2751668233) (lf 8855473106447699329120) (lf 2751668233) (lf 2751668233)) (node (lf 9002839869819446395028) (lf 9445453618654073847820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1013431976714698912) (lf 9445732868219250393148) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926084087873)) (node (node (lf 1253401) (lf 135800424300576) (lf 1253401) (lf 1253401)) (node (lf 1135012671898730676) (lf 7305649324896429572116) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16846282987) (lf 3211601)) (node (node (lf 4362346521) (lf 630578721601978376) (lf 4362346521) (lf 4362346521)) (node (lf 1925339) (lf 8707800036183045177370) (lf 1925339) (lf 1925339)) (lf 141303419363537) (lf 8855274908481676066840)) (node (node (lf 10994736874783047434250) (lf 7305757404690416893960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569883) (lf 8191291207615796346916) (lf 14698569883) (lf 14698569883)) (lf 16846250171) (lf 864786797510000686))) (node (node (node (lf 11745353863) (lf 806221308240166920) (lf 11745353863) (lf 11745353863)) (node (lf 2023575) (lf 8707655913298387664908) (lf 2023575) (lf 2023575)) (node (lf 15906676963) (lf 8707863110767084290118) (lf 15906676963) (lf 15906676963)) (lf 3227907)) (node (node (lf 1269787) (lf 98418102698032) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 8781496937186935144468) (lf 12819226783) (lf 12819226783)) (lf 1135039063399416036) (lf 3309933)) (node (node (lf 15235063971) (lf 8781316786604770230280) (lf 15235063971) (lf 15235063971)) (node (lf 14698602707) (lf 792721502327144480) (lf 14698602707) (lf 14698602707)) (lf 2007251) (lf 9150620972045170425880)) (node (node (lf 8707709976289488437388) (lf 8191291192222633558024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1826911) (lf 999907975236206634) (lf 1826911) (lf 1826911)) (lf 141304224719069) (lf 1144019870012129344)))) (node (node (node (node (lf 1089541) (lf 8265006135112823734324) (lf 1089541) (lf 1089541)) (node (lf 132504104607919) (lf 6493920523659648335884) (lf 132504104607919) (lf 132504104607919)) (node (lf 70925010329693) (lf 9445669811227397324848) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887615)) (node (node (lf 14161191059) (lf 1062947927477813256) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559963) (lf 9445669791436188024844) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755045) (lf 1153035862406922320) (lf 66527500755045) (lf 66527500755045)) (lf 3309861)) (node (node (lf 6241394709) (lf 999913478498795600) (lf 6241394709) (lf 6241394709)) (node (lf 9445602263833815416992) (lf 7674566195271317061658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1144046262788374758) (lf 95669054890030)) (node (node (lf 8412526040113757855906) (lf 8781370829800298774536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1108003719927611542) (lf 8781587015776552484896) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549845) (lf 1144008874627416104))) (node (node (node (lf 1351813) (lf 9372026958916594040896) (lf 1351813) (lf 1351813)) (node (lf 33538661720085) (lf 8191048000041778364428) (lf 33538661720085) (lf 33538661720085)) (node (lf 8657838113) (lf 8781541995173441486908) (lf 8657838113) (lf 8657838113)) (lf 70927023743073)) (node (node (lf 810731505810817156) (lf 1071955127537877012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107765) (lf 8117261028144852451348) (lf 8389107765) (lf 8389107765)) (lf 66528037642281) (lf 3359035)) (node (node (lf 14966595743) (lf 1153052358504087662) (lf 14966595743) (lf 14966595743)) (node (lf 5436399625) (lf 8191201130125690634266) (lf 5436399625) (lf 5436399625)) (lf 62129722695761) (lf 810742501127651352)) (node (node (lf 57727649128485) (lf 74773770354696) (lf 57727649128485) (lf 57727649128485)) (node (lf 991257) (lf 90166933143588) (lf 991257) (lf 991257)) (lf 1153058410315284664) (lf 9298167911833444024360))) (node (node (node (lf 92919001325701) (lf 9298276029010826690656) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564857) (lf 738667311682322444) (lf 1564857) (lf 1564857)) (node (lf 1153045214430625952) (lf 8781713131959281877052) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304359002305)) (node (node (lf 2214797321) (lf 98417297391652) (lf 2214797321) (lf 2214797321)) (node (lf 4362592315) (lf 891794094777778196) (lf 4362592315) (lf 4362592315)) (lf 1639371844329750628) (lf 3293533)) (node (node (lf 15100813471) (lf 5682263782215928414216) (lf 15100813471) (lf 15100813471)) (node (lf 7449747535) (lf 8781641055673546145818) (lf 7449747535) (lf 7449747535)) (lf 141303419347121) (lf 8265096191712208519192)) (node (node (lf 130304007577765) (lf 846751503716155400) (lf 130304007577765) (lf 130304007577765)) (node (lf 68725987057755) (lf 990882084955062308) (lf 68725987057755) (lf 68725987057755)) (lf 70926889492573) (lf 1116988376643207214))) (node (node (node (lf 1450125) (lf 806232303356608520) (lf 1450125) (lf 1450125)) (node (lf 4362543145) (lf 8117414146134136815628) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079461) (lf 1071965570348154950) (lf 134706081079461) (lf 134706081079461)) (lf 3547567)) (node (node (lf 119857371898002) (lf 936852088599216188) (lf 119857371898002) (lf 119857371898002)) (node (lf 1581121) (lf 891794097059708948) (lf 1581121) (lf 1581121)) (lf 1135039063399366828) (lf 3285391)) (node (node (lf 55528894308389) (lf 6936669400828223897608) (lf 55528894308389) (lf 55528894308389)) (node (lf 1744981) (lf 7674692299359418548256) (lf 1744981) (lf 1744981)) (lf 2023603) (lf 8855193846986918133790)) (node (node (lf 11879702695) (lf 9445669789237164769288) (lf 11879702695) (lf 11879702695)) (node (lf 105785658228184424664121374) (lf 990906273405468714) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527069) (lf 1080981569856733270))))) (node (node (node (node (node (lf 548869) (lf 1080990365949755494) (lf 548869) (lf 548869)) (node (lf 1071961176731410598) (lf 9445723832432693313544) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122610245099679) (lf 120953259130922) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131196)) (node (node (lf 1450145) (lf 806241099449761800) (lf 1450145) (lf 1450145)) (node (lf 12416622745) (lf 8117459182130410602508) (lf 12416622745) (lf 12416622745)) (node (lf 61029942616135) (lf 8191345275000580702288) (lf 61029942616135) (lf 61029942616135)) (lf 3244301)) (node (node (lf 2214813709) (lf 1112503470458011718) (lf 2214813709) (lf 2214813709)) (node (lf 70922862469153) (lf 8191291198819703324692) (lf 70922862469153) (lf 70922862469153)) (lf 110621361578709332567834670) (lf 3408249)) (node (node (lf 95119098552483) (lf 693629116385280008) (lf 95119098552483) (lf 95119098552483)) (node (lf 16443482325) (lf 7674737335355692335136) (lf 16443482325) (lf 16443482325)) (lf 1859763) (lf 8855446048566051340318))) (node (node (node (lf 2483134469) (lf 9298239976024551850036) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 8191020978444014092300) (lf 16174686381) (lf 16174686381)) (node (lf 70925010329681) (lf 999895881279586352) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230)) (node (node (lf 29138736029715) (lf 1112503466565697548) (lf 29138736029715) (lf 29138736029715)) (node (lf 1126004372998078618) (lf 999876090070286348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243881) (lf 9445732885811436437596) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 6241296397) (lf 1071971072536854608) (lf 6241296397) (lf 6241296397)) (node (lf 1867908) (lf 7305649328194964455450) (lf 1867908) (lf 1867908)) (lf 1974385) (lf 6198817661073102192664)) (node (node (lf 6912548903) (lf 7674584199774221926408) (lf 6912548903) (lf 6912548903)) (node (lf 8120967255) (lf 8781641058972081029152) (lf 8120967255) (lf 8120967255)) (lf 991351) (lf 8264979106917989695528))) (node (node (node (lf 13355786375) (lf 9150666041026793046100) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 6936696424625011425292) (lf 134702859493557) (lf 134702859493557)) (node (lf 141302345490641) (lf 8707800054874742849596) (lf 141302345490641) (lf 141302345490641)) (lf 70926889590849)) (node (node (lf 954862087250813060) (lf 1062947928685772826) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100906021045) (lf 7674566191972782178324) (lf 139100906021045) (lf 139100906021045)) (lf 7315742763) (lf 3375425)) (node (node (lf 14966841503) (lf 630578717441228808) (lf 14966841503) (lf 14966841503)) (node (lf 663561) (lf 891797395594592282) (lf 663561) (lf 663561)) (lf 70926084153425) (lf 1035922482496585752)) (node (node (lf 101716168319113) (lf 7305703361494888349704) (lf 101716168319113) (lf 101716168319113)) (node (lf 14967087323) (lf 8707655926492527198244) (lf 14967087323) (lf 14967087323)) (lf 17114833147) (lf 8855473075661373751336))) (node (node (node (lf 352267) (lf 9150666049822886068324) (lf 352267) (lf 352267)) (node (lf 1466535) (lf 1062926485121482764) (lf 1466535) (lf 1466535)) (node (lf 15772475619) (lf 8781587036667273412678) (lf 15772475619) (lf 15772475619)) (lf 141303956119745)) (node (node (lf 101715094446217) (lf 108863664209962) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575611) (lf 7674638249566820237332) (lf 12953575611) (lf 12953575611)) (lf 132507057873069) (lf 3424613)) (node (node (lf 15101075617) (lf 6936642379230459625480) (lf 15101075617) (lf 15101075617)) (node (lf 7583965263) (lf 936836688792338464) (lf 7583965263) (lf 7583965263)) (lf 9445818464107209818288) (lf 9371909843336049639448)) (node (node (lf 130304812884133) (lf 8117459179931387346952) (lf 130304812884133) (lf 130304812884133)) (node (lf 139103053766869) (lf 9445795905419894161444) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672121417788) (lf 864793394579767354)))) (node (node (node (node (lf 1106053) (lf 1144050656337707128) (lf 1106053) (lf 1106053)) (node (lf 1369129474381430824) (lf 1071931485487693832) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1008928926708973726) (lf 8117459201921619902512) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023824991)) (node (node (lf 11879587981) (lf 1112497968739041288) (lf 11879587981) (lf 11879587981)) (node (lf 16711688377) (lf 8781541968785162420236) (lf 16711688377) (lf 16711688377)) (node (lf 127008828350631) (lf 9445723872015111913552) (lf 127008828350631) (lf 127008828350631)) (lf 3424537)) (node (node (lf 4093861909) (lf 135802974437446) (lf 4093861909) (lf 4093861909)) (node (lf 106115557171361) (lf 9445669795834234535956) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735787) (lf 3416479)) (node (node (lf 95119098552453) (lf 6936696422425988169736) (lf 95119098552453) (lf 95119098552453)) (node (lf 1098999269653364884) (lf 8707755003485306273824) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389566565) (lf 864785697729937448))) (node (node (node (lf 11074084997) (lf 8412724209487914467392) (lf 11074084997) (lf 11074084997)) (node (lf 434227) (lf 5903651734897633214476) (lf 434227) (lf 434227)) (node (lf 8657838173) (lf 1153018270220877872) (lf 8657838173) (lf 8657838173)) (lf 70927023841401)) (node (node (lf 5704687637) (lf 1071955127001006092) (lf 5704687637) (lf 5704687637)) (node (lf 68723839311931) (lf 1062926485121990668) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 8781713149551467921500) (lf 66528037642341) (lf 66528037642341)) (lf 3244337)) (node (node (lf 1302559) (lf 1071977669606621276) (lf 1302559) (lf 1302559)) (node (lf 127008023044231) (lf 936833390257455130) (lf 127008023044231) (lf 127008023044231)) (lf 62129856946225) (lf 6862945483724127797272)) (node (node (lf 15503515811) (lf 8781388844198808289288) (lf 15503515811) (lf 15503515811)) (node (lf 6510256153) (lf 8781650066171335786528) (lf 6510256153) (lf 6510256153)) (lf 2089207) (lf 9150449844055423057960))) (node (node (node (lf 13355901063) (lf 9150666042126304673878) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 8191075021639542636556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 141302345474209) (lf 8781641074365243818044) (lf 141302345474209) (lf 141302345474209)) (lf 70926621089889)) (node (node (lf 14429708439) (lf 990890335050367008) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971885) (lf 8707583860102396117012) (lf 139100905971885) (lf 139100905971885)) (lf 15906726115) (lf 3293515)) (node (node (lf 4362346527) (lf 7674476113383164837896) (lf 4362346527) (lf 4362346527)) (node (lf 876611) (lf 8117504225823265783834) (lf 876611) (lf 876611)) (lf 141303419363565) (lf 7084360455804573614104)) (node (node (lf 828755251310133384) (lf 792708308187611144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14967070931) (lf 891802893152731172) (lf 14967070931) (lf 14967070931)) (lf 17114816747) (lf 9372026945722454507560))) (node (node (node (lf 1302663) (lf 9372063014101892137072) (lf 1302663) (lf 1302663)) (node (lf 2023615) (lf 8117360102938608271372) (lf 2023615) (lf 2023615)) (node (lf 1876069) (lf 8707854103567829532742) (lf 1876069) (lf 1876069)) (lf 9482770504547611443392)) (node (node (lf 828746454143238280) (lf 130853897093162) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325103) (lf 7674692292762348781588) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 3195245)) (node (node (lf 2886000675) (lf 8191020976244990836744) (lf 2886000675) (lf 2886000675)) (node (lf 16107962577) (lf 7674638256163890004000) (lf 16107962577) (lf 16107962577)) (lf 2023669) (lf 8855464059666025971736)) (node (node (lf 1062952877965025444) (lf 8781541966586139164680) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 138553499295962) (lf 103361072824362) (lf 138553499295962) (lf 138553499295962)) (lf 139105067180221) (lf 1008911881190768704)))) (node (node (node (node (lf 1335431) (lf 9150620984139798331438) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 9445804897225986129928) (lf 11879702701) (lf 11879702701)) (node (lf 1843297) (lf 936845486496284720) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 1812111379) (lf 1112510063367127048) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 936825695286984716) (lf 1531963) (lf 1531963)) (node (lf 1108012517094375590) (lf 9445732879214366670928) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326241)) (node (node (lf 6241624091) (lf 1153030368271532102) (lf 6241624091) (lf 6241624091)) (node (lf 9445602264933595545776) (lf 1153002877058088980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407411994799) (lf 3211649)) (node (node (lf 99517413499013) (lf 8191075019440519381000) (lf 99517413499013) (lf 99517413499013)) (node (lf 122609976533143) (lf 8191291205416773091360) (lf 122609976533143) (lf 122609976533143)) (lf 16712114389) (lf 1035922483570327592))) (node (node (node (lf 1155205) (lf 9371954901322555981888) (lf 1155205) (lf 1155205)) (node (lf 1466531) (lf 7305604284502109274124) (lf 1466531) (lf 1466531)) (node (lf 70925010313249) (lf 8191246184813662093372) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808625)) (node (node (lf 99516071190661) (lf 1112503467102568468) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575925) (lf 5903651739295679725588) (lf 4362575925) (lf 4362575925)) (lf 66527500738601) (lf 3391797)) (node (node (lf 122606352326811) (lf 135805658841192) (lf 122606352326811) (lf 122606352326811)) (node (lf 126458200121478) (lf 7305757414586021543962) (lf 126458200121478) (lf 126458200121478)) (lf 70926084202545) (lf 8412471985918548705304)) (node (node (lf 1384489) (lf 891787497708011528) (lf 1384489) (lf 1384489)) (node (lf 991329) (lf 1153009474127855648) (lf 991329) (lf 991329)) (lf 113643749955258445950943288) (lf 8855401018067335692328))) (node (node (node (lf 9740061028098481635332) (lf 9150666047623862812768) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002857884217955877012) (lf 6493992581253686394892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564941984) (lf 1062952873401057340) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116061638510497148122693696)) (node (node (lf 18143619751945) (lf 806241101328810020) (lf 18143619751945) (lf 18143619751945)) (node (lf 1135012671898730668) (lf 7674584206371291693076) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1126030764565946594) (lf 3293521)) (node (node (lf 10625756967207516225560) (lf 8707493781512778776584) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1917146) (lf 8781587012478017601562) (lf 1917146) (lf 1917146)) (lf 141303419363505) (lf 7822284261949826400280)) (node (node (lf 10994736881380318601226) (lf 7674692286165279014920) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16846119067) (lf 936838889426518052) (lf 16846119067) (lf 16846119067)) (lf 16846119099) (lf 1008901985586118702))) (node (node (node (lf 11678236806) (lf 1112466082901360648) (lf 11678236806) (lf 11678236806)) (node (lf 9076653869361316282518) (lf 8781442889593360089100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307497681061) (lf 8781650087062056714310) (lf 130307497681061) (lf 130307497681061)) (lf 3293443)) (node (node (lf 3959676955) (lf 1062947930162167856) (lf 3959676955) (lf 3959676955)) (node (lf 17114325167) (lf 7674737328758622568468) (lf 17114325167) (lf 17114325167)) (lf 1080994218402152620) (lf 3342701)) (node (node (lf 15235080355) (lf 9445399573259522048008) (lf 15235080355) (lf 15235080355)) (node (lf 14430134419) (lf 8707655924293503942688) (lf 14430134419) (lf 14430134419)) (lf 2007219) (lf 9150666008041444212760)) (node (node (lf 1433647) (lf 936823496263729160) (lf 1433647) (lf 1433647)) (node (lf 69825364418591) (lf 108858631045162) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533) (lf 1008922876307046484)))) (node (node (node (node (lf 872488965) (lf 8855301945472603127860) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 6936642381429482881036) (lf 16174686383) (lf 16174686383)) (node (lf 53332690051105) (lf 8191345257408394657840) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824415)) (node (node (lf 10403111059) (lf 1071955126732570632) (lf 10403111059) (lf 10403111059)) (node (lf 138001394393243) (lf 8191345237617185357836) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047274597) (lf 8781713142954398154832) (lf 7047274597) (lf 7047274597)) (lf 3326245)) (node (node (lf 4093911053) (lf 1112511167710609488) (lf 4093911053) (lf 4093911053)) (node (lf 581699) (lf 8117288053041151606810) (lf 581699) (lf 581699)) (lf 1080995317913796782) (lf 123156845822019)) (node (node (lf 8412490009117514285188) (lf 9445453616455050592264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1108007568553853078) (lf 9445669802431304302624) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980549813) (lf 7084360464600666636328))) (node (node (node (lf 1105927) (lf 9298276011418640646208) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 693631315408535564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010214945) (lf 9445624781828193304636) (lf 70925010214945) (lf 70925010214945)) (lf 70927023743041)) (node (node (lf 954846693886673028) (lf 806232304564568090) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11658900736126696767540) (lf 720657307058569236) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 7584161833) (lf 3440955)) (node (node (lf 10671579287) (lf 5460866824533992112136) (lf 10671579287) (lf 10671579287)) (node (lf 860231) (lf 846761399320805402) (lf 860231) (lf 860231)) (lf 62129722695729) (lf 864785696656195608)) (node (node (lf 57727112224777) (lf 1062924286098227208) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 7305703376888051138596) (lf 1794139) (lf 1794139)) (lf 136905708437688) (lf 9371954888128416448552))) (node (node (node (lf 11342651529) (lf 9372063005305799114848) (lf 11342651529) (lf 11342651529)) (node (lf 1515687) (lf 891789696731267084) (lf 1515687) (lf 1515687)) (node (lf 6913040483) (lf 8117504250012521594950) (lf 6913040483) (lf 6913040483)) (lf 141304358772929)) (node (node (lf 84626873552489231146975240) (lf 135800692736036) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362592287) (lf 936830091722571796) (lf 4362592287) (lf 4362592287)) (lf 1639378441600868458) (lf 3162463)) (node (node (lf 123708011454623) (lf 5903624711100845686792) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989319) (lf 1071941381092343834) (lf 6375989319) (lf 6375989319)) (lf 132507057660081) (lf 8855392002071987912728)) (node (node (lf 103915728511117) (lf 8707709954294892953608) (lf 103915728511117) (lf 103915728511117)) (node (lf 8389369947) (lf 999889284209819684) (lf 8389369947) (lf 8389369947)) (lf 70926889492541) (lf 837768498280611892))) (node (node (node (lf 1712269) (lf 1112477078017802248) (lf 1712269) (lf 1712269)) (node (lf 4362543129) (lf 8191201122429109239820) (lf 4362543129) (lf 4362543129)) (node (lf 15906676901) (lf 1153030364848783430) (lf 15906676901) (lf 15906676901)) (lf 3211529)) (node (node (lf 119859250970779) (lf 1112503469786923068) (lf 119859250970779) (lf 119859250970779)) (node (lf 35738221944865) (lf 8707754996888236507156) (lf 35738221944865) (lf 35738221944865)) (lf 1957999) (lf 3309935)) (node (node (lf 10773132748219717271556) (lf 7305604282303086018568) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6241820693) (lf 8117414157129253093408) (lf 6241820693) (lf 6241820693)) (lf 2056419) (lf 1080958479173025822)) (node (node (lf 12819243183) (lf 8191345235418162102280) (lf 12819243183) (lf 12819243183)) (node (lf 105785658228184424395685918) (lf 999913472794427434) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527037) (lf 1080987067414872160))))) (node (node (node (node (node (lf 286727) (lf 1117024660526923888) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 999873891047030792) (lf 1450033) (lf 1450033)) (node (lf 140202699612319) (lf 1062970465587003434) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345000124)) (node (node (lf 1712289) (lf 1112485874110955528) (lf 1712289) (lf 1712289)) (node (lf 16711622837) (lf 8191246158425383026700) (lf 16711622837) (lf 16711622837)) (node (lf 108203214755541699262988326) (lf 990906274210873424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260685)) (node (node (lf 4093911067) (lf 1112510067527876678) (lf 4093911067) (lf 4093911067)) (node (lf 96718788228421268288241696) (lf 936830093333495828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 125905424130211) (lf 6051252706886319079432) (lf 125905424130211) (lf 125905424130211)) (node (lf 14832803989) (lf 8117459193125526880288) (lf 14832803989) (lf 14832803989)) (lf 1728691) (lf 783720904437121064))) (node (node (node (lf 2483200005) (lf 9372026952319524274228) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607913) (lf 666609717644263436) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332689952801) (lf 8781650074967428808752) (lf 53332689952801) (lf 53332689952801)) (lf 9445881518900173848766)) (node (node (lf 3556941843) (lf 999897532962947084) (lf 3556941843) (lf 3556941843)) (node (lf 1548349) (lf 8707863078881247084556) (lf 1548349) (lf 1548349)) (node (lf 8121032807) (lf 1062970465587101788) (lf 8121032807) (lf 8121032807)) (lf 3326251)) (node (node (lf 6241624085) (lf 1112519963803762768) (lf 6241624085) (lf 6241624085)) (node (lf 15302557828) (lf 7674584209669826576410) (lf 15302557828) (lf 15302557828)) (lf 62129856946281) (lf 8855148807692109463576)) (node (node (lf 11745435815) (lf 8117306057544056471560) (lf 11745435815) (lf 11745435815)) (node (lf 991319) (lf 9445723845626832846880) (lf 991319) (lf 991319)) (lf 1040503) (lf 8855274917277769089064))) (node (node (node (lf 1237127) (lf 9372026969911710318676) (lf 1237127) (lf 1237127)) (node (lf 101716973625493) (lf 7305631306099873546252) (lf 101716973625493) (lf 101716973625493)) (node (lf 141302345490593) (lf 9445669817824467091516) (lf 141302345490593) (lf 141302345490593)) (lf 70926889525345)) (node (node (lf 2080579607) (lf 891811143248035872) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021037) (lf 8117288049742616723476) (lf 139100906021037) (lf 139100906021037)) (lf 7449960491) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 6493884492663606050824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047094281) (lf 8707755000186771390490) (lf 7047094281) (lf 7047094281)) (lf 70926084153393) (lf 1080958478770372632)) (node (node (lf 6789194545579406164104) (lf 7674638242969750470664) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832853203) (lf 846766896878944292) (lf 14832853203) (lf 14832853203)) (lf 16980599019) (lf 9150620980841263448104))) (node (node (node (lf 1155085) (lf 9298240002412830916708) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 1071933684510441484) (lf 1466519) (lf 1466519)) (node (lf 15504007331) (lf 9445669823322025230406) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700960)) (node (node (lf 6789122479188201341064) (lf 114361222430762) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575599) (lf 8117360107336654782484) (lf 12953575599) (lf 12953575599)) (lf 139104127639781) (lf 3408231)) (node (node (lf 1008911880453079192) (lf 7305577260705321746440) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 62128917192783) (lf 990879885126090784) (lf 62128917192783) (lf 62128917192783)) (lf 1153054011731607728) (lf 8855446045267516456984)) (node (node (lf 130303739076749) (lf 8191246156226359771144) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103322218709) (lf 936845484885409834) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792886373586534460) (lf 1008908582655885370)))) (node (node (node (node (lf 1204357) (lf 8855301942174068244526) (lf 1204357) (lf 1204357)) (node (lf 1369155862660497448) (lf 1152996279988322312) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1144037465621479582) (lf 891809490222497840) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023726687)) (node (node (lf 14027202701) (lf 936847137911209992) (lf 14027202701) (lf 14027202701)) (node (lf 12416524441) (lf 9445624755439914237964) (lf 12416524441) (lf 12416524441)) (node (lf 131407143297191) (lf 999913473465630800) (lf 131407143297191) (lf 131407143297191)) (lf 3490077)) (node (node (lf 6241345557) (lf 1062958375723958342) (lf 6241345557) (lf 6241345557)) (node (lf 141300197728433) (lf 990873288862040084) (lf 141300197728433) (lf 141300197728433)) (lf 140203907735783) (lf 3539325)) (node (node (lf 125905692598437) (lf 7305631303900850290696) (lf 125905692598437) (lf 125905692598437)) (node (lf 1761367) (lf 8781541979780278698016) (lf 1761367) (lf 1761367)) (lf 8389566517) (lf 954857690277511208))) (node (node (node (lf 1122437) (lf 8855446067257749012544) (lf 1122437) (lf 1122437)) (node (lf 483379) (lf 693631311247785996) (lf 483379) (lf 483379)) (node (lf 6510321697) (lf 8781713125362212110384) (lf 6510321697) (lf 6510321697)) (lf 70927023841393)) (node (node (lf 99516071190675) (lf 98416223141908) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124085) (lf 1071933684510949388) (lf 4094124085) (lf 4094124085)) (node (lf 7584161893) (lf 1062971565098729566) (lf 7584161893) (lf 7584161893)) (lf 3309873)) (node (node (lf 52229017165851) (lf 129754385449064) (lf 52229017165851) (lf 52229017165851)) (node (lf 15436792007) (lf 990876586591207450) (lf 15436792007) (lf 15436792007)) (lf 70926084202601) (lf 7822176175558769311768)) (node (node (lf 11745419399) (lf 9445471630853560107016) (lf 11745419399) (lf 11745419399)) (node (lf 991317) (lf 9445732852826087604256) (lf 991317) (lf 991317)) (lf 2023655) (lf 9298023796645367906344))) (node (node (node (lf 13356032135) (lf 9372026971011221946454) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 720652913172807692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 141302345375905) (lf 999902478349353020) (lf 141302345375905) (lf 141302345375905)) (lf 70926621089857)) (node (node (lf 14429642887) (lf 999897534305124384) (lf 14429642887) (lf 14429642887)) (node (lf 864795044787683500) (lf 8781370836397368541204) (lf 864795044787683500) (lf 864795044787683500)) (lf 16846266603) (lf 3342667)) (node (node (lf 6509830175) (lf 8117197971152999383048) (lf 6509830175) (lf 6509830175)) (node (lf 876635) (lf 8191291202118238208026) (lf 876635) (lf 876635)) (lf 132507192107217) (lf 8855247886883911794712)) (node (node (lf 828759099802173576) (lf 8781442887394336833544) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16846151899) (lf 8707755005684329529380) (lf 16846151899) (lf 16846151899)) (lf 17114816731) (lf 9298275998224501112872))) (node (node (node (lf 1433735) (lf 9372081028500401651824) (lf 1433735) (lf 1433735)) (node (lf 1368215) (lf 8191147079233580695564) (lf 1368215) (lf 1368215)) (node (lf 59930430971941) (lf 8781641079862801956934) (lf 59930430971941) (lf 59930430971941)) (lf 9482761497348356702400)) (node (node (lf 828750302635278472) (lf 891811144321777712) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325087) (lf 8117414150532183326740) (lf 12819325087) (lf 12819325087)) (lf 132507057823917) (lf 3244397)) (node (node (lf 6644129827) (lf 666607518621007880) (lf 6644129827) (lf 6644129827)) (node (lf 14430150867) (lf 8117360113933724549152) (lf 14430150867) (lf 14430150867)) (lf 2056437) (lf 9150611964845915668504)) (node (node (lf 1062946280693858444) (lf 9445624753240890982408) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 138553297944788) (lf 936857579513495594) (lf 138553297944788) (lf 138553297944788)) (lf 139105067049149) (lf 1080969475228827712)))) (node (node (node (node (lf 1335443) (lf 9372026949020989390894) (lf 1335443) (lf 1335443)) (node (lf 11879702697) (lf 5682263784414951669772) (lf 11879702697) (lf 11879702697)) (node (lf 6510338141) (lf 8707800048277673082928) (lf 6510338141) (lf 6510338141)) (lf 141304358985951)) (node (node (lf 10134659219) (lf 98415418343432) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 8707800028486463782924) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108016365720617126) (lf 1062963868517335120) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195173)) (node (node (lf 2214764557) (lf 990906279244038224) (lf 2214764557) (lf 2214764557)) (node (lf 9445602264933595480224) (lf 6936696432321592819738) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203773485231) (lf 756688302966505483)) (node (node (lf 125906229502117) (lf 720650714149552136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1108007568553951430) (lf 936836690403262496) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712114357) (lf 1080958479844114472))) (node (node (node (lf 11074183301) (lf 9150666030031676768320) (lf 11074183301) (lf 11074183301)) (node (lf 1466515) (lf 7674539165976971395084) (lf 1466515) (lf 1466515)) (node (lf 8657838161) (lf 891816087292264508) (lf 8657838161) (lf 8657838161)) (lf 70927023808609)) (node (node (lf 117108257235077) (lf 98416223649812) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723839311925) (lf 6493947549655459119124) (lf 68723839311925) (lf 68723839311925)) (lf 7047258153) (lf 3522869)) (node (node (lf 10805829783) (lf 140749501890664) (lf 10805829783) (lf 10805829783)) (node (lf 663623) (lf 7674692296060883664922) (lf 663623) (lf 663623)) (lf 62129856716849) (lf 8855193843688383250456)) (node (node (lf 26940786663433) (lf 936823494652805128) (lf 26940786663433) (lf 26940786663433)) (node (lf 794649) (lf 8781713116566119088160) (lf 794649) (lf 794649)) (lf 140754200477940) (lf 8855446054063609479208))) (node (node (node (lf 11342520455) (lf 9298240000213807661152) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730989123072213014) (lf 7305649320498383061004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9445746397716005126304) (lf 1071960072790016060) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 116061638501487749844697152)) (node (node (lf 2214797333) (lf 891811143516471332) (lf 2214797333) (lf 2214797333)) (node (lf 1135011022429913260) (lf 8117306064141126238228) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1941613) (lf 3342673)) (node (node (lf 10805829785) (lf 8781280757807751200776) (lf 10805829785) (lf 10805829785)) (node (lf 5436465223) (lf 9445669799132769419290) (lf 5436465223) (lf 5436465223)) (lf 132507191877809) (lf 8265006119719660945432)) (node (node (lf 10994736881380117200906) (lf 8117414143935113560072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956933029675162) (lf 8781587017975575740452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701) (lf 1035923583350390830))) (node (node (node (lf 1155209) (lf 806225706286743560) (lf 1155209) (lf 1155209)) (node (lf 3825639449) (lf 7305757406889440149516) (lf 3825639449) (lf 3825639449)) (node (lf 15369789605) (lf 9445732873716808532038) (lf 15369789605) (lf 15369789605)) (lf 3318163)) (node (node (lf 6107389979) (lf 891816092325429308) (lf 6107389979) (lf 6107389979)) (node (lf 17114325151) (lf 8117459186528457113620) (lf 17114325151) (lf 17114325151)) (lf 1135039063399415980) (lf 3162479)) (node (node (lf 1017911383462019235) (lf 5903651732698609958920) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14698569875) (lf 8781442900588476366880) (lf 14698569875) (lf 14698569875)) (lf 2056439) (lf 9298239960631389061144)) (node (node (lf 34637904994347) (lf 8707800026287440527368) (lf 34637904994347) (lf 34637904994347)) (node (lf 105785658228184424664186958) (lf 1062958370958917674) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653501) (lf 1117009267364134996)))) (node (node (node (node (lf 1409359877) (lf 8855392017465150701620) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766697) (lf 7305577262904345001996) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338129) (lf 990888682024828976) (lf 6510338129) (lf 6510338129)) (lf 140203773386943)) (node (node (lf 14161240211) (lf 806241099718197260) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 990868890815528972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731273498665) (lf 9445795929609149972560) (lf 57731273498665) (lf 57731273498665)) (lf 3162411)) (node (node (lf 6241394701) (lf 114361222627408) (lf 6241394701) (lf 6241394701)) (node (lf 15369674885) (lf 8191075029336124031002) (lf 15369674885) (lf 15369674885)) (lf 1144046262788374702) (lf 1008901980485607470)) (node (node (lf 8412526037914533249156) (lf 738665108498317320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 712789) (lf 8191345248612301635616) (lf 712789) (lf 712789)) (lf 16443547861) (lf 8264952085320225423400))) (node (node (node (lf 4764803079) (lf 9372062987713613070400) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 8781343810401557757964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025212113) (lf 8117504244514963456060) (lf 123710025212113) (lf 123710025212113)) (lf 70927023611969)) (node (node (lf 954862087250813074) (lf 98416625795098) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115557187757) (lf 6493974571253223391252) (lf 106115557187757) (lf 106115557187757)) (lf 8121032745) (lf 3506491)) (node (node (lf 12819095707) (lf 5682227753418909384712) (lf 12819095707) (lf 12819095707)) (node (lf 581641) (lf 7674737332057157451802) (lf 581641) (lf 581641)) (lf 70926084186193) (lf 954857689203769368)) (node (node (lf 57727649128457) (lf 1071931485487185928) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376104027) (lf 7674638258362913259556) (lf 6376104027) (lf 6376104027)) (lf 140754200477880) (lf 8486529186987256873000))) (node (node (node (lf 756688309476966532) (lf 9372081019704308629600) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515671) (lf 936825693676060684) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 8191291226307494019142) (lf 15504023779) (lf 15504023779)) (lf 141304224751841)) (node (node (lf 88520954929301) (lf 1071955128611618852) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358271) (lf 990873288056324116) (lf 8523358271) (lf 8523358271)) (lf 1639378441600868452) (lf 3318163)) (node (node (lf 12953329817) (lf 6051198663690790535176) (lf 12953329817) (lf 12953329817)) (node (lf 7449731143) (lf 7674584212968361459744) (lf 7449731143) (lf 7449731143)) (lf 141303419117745) (lf 8265105198911463276568)) (node (node (lf 130304812916909) (lf 8781496930589865377800) (lf 130304812916909) (lf 130304812916909)) (node (lf 12839492374438441861204) (lf 1062939679261524004) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889361469) (lf 864790096044884020))) (node (node (node (lf 1319049) (lf 806234502379896840) (lf 1319049) (lf 1319049)) (node (lf 8120639513) (lf 846753702739410956) (lf 8120639513) (lf 8120639513)) (node (lf 16443547813) (lf 8781713137456840015942) (lf 16443547813) (lf 16443547813)) (lf 3227913)) (node (node (lf 119859250946194) (lf 103366106349628) (lf 119859250946194) (lf 119859250946194)) (node (lf 70922862567473) (lf 8781541973183208931348) (lf 70922862567473) (lf 70922862567473)) (lf 69826572574767) (lf 3342703)) (node (node (lf 10773348927599102173218) (lf 7674539163777948139528) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14832804051) (lf 8191201133424225517600) (lf 14832804051) (lf 14832804051)) (lf 2056403) (lf 7084360459103108497438)) (node (node (lf 16040468655) (lf 990866691792273416) (lf 16040468655) (lf 16040468655)) (node (lf 123710025195735) (lf 114356189265962) (lf 123710025195735) (lf 123710025195735)) (lf 139104664395965) (lf 1117015864433901664))))))
set_option maxRecDepth 524288 in
private def p24522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35bc6b48b18921324245238d6f02320f446758a1e92130474094811102462e1c58c8d8315851a2e361868a91f3110c1e28cec80a72a341ac8053027604c461a8b4300f204445434053951a04b41ac8909186a30e45bc814102862cd402989d3020a01dc53b405386961374376870b0d561a4447c835b18760d6461a8109020630cc5758af9187a10f4182805295f318641e2844107d62bf4205497d823a2a1a484c97d06b22e240908c6912122a34083811916862be409f8099079603fc15085d306a9014e0aa8053042525f61a28a8d0282357c6b7810700ee25f26c2c6ab04211a7e34f87090d5135be08e81071469357e546898f1abe01dc6b4c111148d2bf61c0839a951b0d6c57e8359151a30d461e8c39187635e46198d6916f201fc4e98d8100f229da6b4c359186a042408d8b351afa2baa546c35b15fa0d646b4807f151a362c4f2812900f2252a546cd6906b235bc5468c731b0201e45434d6f95fa01e46b74a8d86b60d6457e8d691b0a111c03c8a8c9b1f16c41cd4a8d86b62a3430c840f07a2363c5458d91825231b26c7cd81150a045451a4d8580f22a346b78d7918e636045434d6f990236045474a8d98fe36045464d6986b62bf41ac8d6f00ce01dc1a28d691b1636126c4c3c5081d35be1b182071b120bf46b7870b0d5608440fa8d8d80ea01040494d6f86961bb426e8d6e9b17279c4f689ef1af30f1430c8d789b130d641ad8b9117122e3c6b08619170e361e1e28d798882103a6b4ca4700ee263a57ecd6906962bf426e86ed0e160d1403b89d300f21aac17f821103ea01d403b800d008e263c6bc8d85824227926bcc715131e10f432a860b111a0d644f383c508260e6c1bf83229ad30d2c57e84dd0dda1c2c3558363068a35e403f894b13a635a40948111004627944be89671b0702646804d799afe01046bc80749b0300746b44d7f840e024a6bcc1f504220bfc1828b7895fb30e417f8d7f00f230e417f8d7906b231cc3158363040e0c5c5c6843d15fa31b41e28d729aff30e45458d6f0e161aac10881f500ea004c094811118da34045a34d6f951635bc08e807f171935e661c835918e62bf463684431af22e3257ecc3906b231cc08a8127168e2bf46bec0991af70f4407d4d799aee04745454d7780ee35d61a289ea9ae7103c4178d718a1a15926b7c6830dda0d2c26e89eb151635b600e80689ad7353c36a4d698696354a6b3c5b10b5a104a6b2c5b10b5a102a6b1c2650b0a124a0e2c1c500bd35860948a469abf04ec0a08b189abb10e45c34d5b8c32103a6acc02f00bd355e0dd8cd69aa7354c0344d55846e08d400c4d53997613726a8c42b08722e7a66ac01d037e33526a7c6df0d5d353609d840c9a97352c6a6841f085632926a6cd4b191a105c64a4d4b884210dc2168c849a93003c0354d4780720e1c1914d45826e04e413a4d43805e0c92379c6df0de50c9e01d83269a830a3c0774d3f86a61032286c50d06a934f606583989a1316b41788d088c4b16b43124d3b858e172c3024d398132006269bc3830b1134d60b586988b7b16ac2de4d339486044c5b74d3188860fb2367c6cf06a134be12482d29a5b1a2c36186d68cff1c0c33f4d2b8e161bb2694c48b0665349e12e83188533047c599422f845e03d414c4d25845e0a622dfc5ab0b7d1c4e36287118e261c42691c26b063134861a48c2c9a3f0dbc1cd4d1d89b6346e23683248d771c4c35d4d19822625da35ac6b5047d16e62d585b89a2f152c2a08535193916ee2d585ba998b16ac6624d158afe181a578c2f50a391ade0948af08cf719ec35b423f845a08fa689c5ad0b8a188212ac23104a934462e286048e0b08c414082508d6b1ad43824d0f821e28b2380cb59153e04145d0468d8e0e1a32374c7010dd134362d58597050e16e2685c45f09291ad638686b49a1317443124ab5823e2ad2683c5a104a534160898105158d093e118824e84a708c41294d03898a13723a4c5c50c450eae3a483ab0e7d06ce0b881b29a030f2c07d424d8462093267fc79d055e1e8a67ec2330b960a8a67dc5b101920dbc1cc4cf98b56164c6704cf78b32182467ac57d09010a7e119829e99e316ac6784cf38b36182266ec5ab19b90c6e2d781ad08ce124a078c56f0afe0e32074c0f104be03a218bc31b04b60c5a3d6c7b10f5218dc3d64cf1852216542de4cef906a2164327885c90d720dc435863310d933b61c383ea99d7026407d4ce9851e073a673c289039e0c56134831499bf0a342df47b98f7216ac3998cdf0f71339601a832499c716ac14885be83a3032407741cb839609740e84ce1852216f266fc2930b7d337614985bc99b706c422f849299b3164c2db4cd7804a3356034820f19a71a0c38586aa83a701940e94cd18e121a7a36cc6fb0db1333e2658ccf002205dc24a847d0a360ca427985cf0b360dc42c44ccf835a06ac28e46a58b32162233bc6770d49333626583548d371b7c34d4ccb8a9e132c27a46a18e161a82664c3d106a91a66012869900d301840344cc7898e07e40e94cc5852216ee2c885ba99870a2c18c4cc18a5a136a65fc4c509b532f634f87090d0132ee37986df0d111a660c0868503271c0c34c4187830e064c00c4cb9808a0cca65bc28b02be03ba258ccb710d212c43e34cb78932127c3e441a98352124a65ac0c9073132ce0c2818d0031) (q (ReplayFast.packedGroup 6 0x8e6289805304720d5c03b8691867e2752289c05306ae08e45bd835d188229e40828117023e2cdc5768a8d187d08e6029835d06ae0d2c11c85130d2232146488b950bc61374376870b0d560bf403b89f3042606fc64746918472014c3488b5706ae0504083812116992d5e1ab8aeb820e04640908a77969a35f4581478380ea004c08046fb96ae0a5c60146c1802a0672348c23900a60d5c5c986910282045458d469180a60d5c11c8659972604540938b1b1afa2b1232acc8502522a4a289c05306ae08e4289811d02422a42289cb930252292211cc5130f061164029865904720be61ab82bd867e01dc4fb423980a6144c32c8783040e0c5c57582fd082a0d5c1a58107047204b40a08b570bba01dc26e897f0dda036c385869102a908e608c810705fa0f1402983570696359c58085dd09ba1bb4378870b0df61aac38a86c10caa182c20982391ade340404f809d073508e6103803114ee01ac118823904220af40fa829500ea0be402480471b2a07b2580cb0d1b062d5a57ecb551b062c2a575c35700ee0cfc4c84a77806208440fa80750026011c57e80c28f07014c289865908822e2232cc35714ee2e3461b811d020e046451b8d831441144e02986590a260d741ab8783172a041c08c8aeb169e2c141e5803101320fac03580ff0b3634ea3c1c207062e0d5c6b08b9905fa0d5c1e28b010f0535c628b83549ac30f14103831706ae358417e8d71028233b46b74d71840e1e0e2078d731ae21e0a6b0c51306ae0d2c5ce85dd05fe1374376870b0d5601dc4c88213037e2e5a289ca7706ae0f145c68513023a2a5a289c3570a2630de0a08d608a270bf4103835f06ae0d2c6c6840f03ea144c2ee84dd0dda1c2c6c24513862e144c6504b8d949204440918b1b151a2b12580c141020e2d4a32cc053171a2e241af8357078a2c0461b86590c3235e42058141028616c457c8d6f820e046455c465985fa19640a0810716a919666c386590cb620bc3c1c14f0f0530de1af835711962e6c6bc814102862c6c57c810d15892e360298b8d14ef0d741ab8a76971b014c5c683571af2050461b8d61823a041c51b4c379492044458d4b8d86be0d5c5cd811d15312e261ab835d00ee27cc1a08c8e96f311b426d4aeb820e0fb41e58b4e94ef2a4c08e8b9488971864225405380a6021c5c440539712014c5758c3316f201f453b4b79823e2de2575cb8900fa014c5bc8a771a8e045c5754b8980a630c41a18c36951f05046be46938dda1c2c369444b8cd6199c1468313028a080c20783530a3d014e349807d00a6112c5478d911ac12a3e029844b0bc63584349811d010e2e1a543c26b0625112e225807d0d25112e3498a8f15162a1c225811d17192a1e5478a8718e60d8463f8a8b121e244434980530bae357c1e58b47020a2e226afcd5f07d12e461c2837f16852e260438b8c951f1a4c02985dd1712112c2248b91023a2a3a5c4c053150e1a4c2eb85dd010e2e241f683cb1add36861c38d749b3700ec1924b8997122e441b08b8f1b33154c1b64d7580720ca26afc3851a3f0dfc6bb4c3b8cd6199c14683128ea31d341588750950f014c2eb869312fb10fc58046af84660a82349c05312fa2a1c6318d9b0bc601e42eb8b8505fa347c0968d6907960fb420a8c3b01b6055434986df0d5e084c0df8c609a3f2e146b480f30232357a5a5c44116030f141f64a8780a62a1c4be80771aea178c1a289e4950f25f403c897d150e0d6403b8b008d2b1b0c34a4b01868a279a543c35b00a6175c543814102862c042ee8b8d020e2d1a580cb011a3e2e440838b4a9aef2d0c1aa4d1f878a110430c83e91907102c5a4c5b11a3d2d0e26984d10b112c065c7810716912a1e02985d712fa2a1c2ee8d76950f0f145438d791722041c08c8b4b19d62c02543c35b078a3664641497d80a625f46b08d9b150e01fc5a18129068e31aa6cec13b1879366e63185e318b92a1e029897d1ac204745434d619516178c5424a879ac22e1a4bec05312fa366c5438c6315061774633844d1b3a0f2c0888b3e950f0d6463985dd18ee11346ce83cb150d367e1c383f09b3b175c1f64d9b8bae34c61e28d3092fb24246cd835912fa2e226cdca83023a2e126ccc44107d9365e0cf8d95848e09d26c9cc7518ca0d8462f4c7586b60d6463a45138a26356e0f887ee9a230f146bc8d11081d30f62238d5a986b187c2074b43929604a44f24b3585de291e2e582a080a7291c03c8a4700a62cd2543ca8702222d0a59ac07f010e318c5418d8113c52c662e882a0948f014c5238c3d148e2c640298b3505fa01f40908119020e0d2c62f8c631ad22bd462e8d5f09ba00c404c83cb025a1bb437880ff0e161bec14a86910d820af411c8c34948f014c5238c3914ee30c46c0808313a5291e58c834b148e0bf46b7811d023204845438a8b143e2a1426e80991a020f2c37686f1025a03fc38586fb052a1a4435586c1057a084c11c8c35005600dc4a581b914ad30d605d80d308460552523ca471ac2048c5c38d4715852c660298b19187a2c640298c35028201f46b44d8b820e04345614d69970a041c59f4c359632014c61a81070232048403e8d5f967e2bd46c18c5c987b01f46184c3b80ee01f44f14c359632014c59ac07d17092c664848b7914ee041408b811f166a2bac6198a8d8282360a484c9090282) (ReplayFast.packedGroup 6 0xbc43574615888636222d4c10b1a09075e03281d6890f16a424344898b5212220eac06503a916d60328cc68b4b16942da46138b4e185211ec5a70c2508b6116823c8dbb08cc523436786ce0d5c63a46c38e0e1b9233cc6c30cf11a9e36186a68d3b1b0c34e43518e160d42005c70b00151a5e38586968d1f1b8434746cd8e1a1b8a339c7030ce519c638486708d971c2437b46c98e121b721a8c6cb06a11ae636683508ce31b241a842578d72095a005c671001519e633c800a8ceb19d400546738ce6002a54ec3751a791d262d68748951b16bc6854a818b56336253ec5ab19bd29de2d58ce0947716bc66d46218b5a1882152c23305490a8e11982a28c5316b431446238b5a188a2dbc5ab0b6d189e2d68626814308dc05042518462094224ac5af092912462d78490835316bc0d444938b5e124a24bc5af092d05de11a8176946716c465a43978b620e5a1ccc5b107310e762d8839c8af715ec6b14a2980760e144eac47f065124261e489088dfb27541a48c42836707ec0d946df8dbe1bf2512c60f0a111f9e1e284431a9908e601b819c83470cf462140538472068c62280530a7a310a0d1c05306ae150c61c419b834600440cd439b86e20f5a1b2c13d04e908e6029823906ca0e6c3f34909878e16223f3c05304720d94631853d18c11ac60018659800e01521cdc35d192214f464743679b260d741af8c9286cb0d5c1ac854318e50be61e284431ae2103a11cc05305f20d9409d8079047228a41ab8a7684730d9403c813b05f229dc1b2844700f204ec0298525040e0d5c2a18367047230f41a983d103e22fdc30d829f0fce2d1a1b2c2f906ca0d5c22581410735112e225811502422c6a225cb93020e2d321cdcaeb0cb10d9617c8365170a048462e436586ca014a17cc053078a0be409d84431ace103c1cd8a2906ae0d7c35889091246112a484c05314520d5c1af86b1078a103c6b385411252112e6af83551a22145c2cd859900ea0034194439b878a0be403f80531b3a08e41ab835f067e27e217cc0530736112c514835700ee0be42a0833f13f51ac668b8ca088970f140298525040e110448486191af2112c512840b0282050c2f985b115f228cc1ab86b09467014c6b48d8b0a862d1a484c05304720d5c1af8b9b020e04645aa814115f90e6e029890906ae0e6c519811d152e150454d4a33973215045ce439b873624241ab83c500a6149410384410c3235e42258a25081605042f986b18b620fac1b786b1168635bc46447e7852e1f9a514ca2918c6152c6404a298a82150c6334a258c3235e4038851e8737014c11c835706be3274150c53d193108e611c8c6306b631fa11cc52d0a863192029c2a10472014c1ae839b18a2081c03e8a7d0106021c4ec8b7f1b02041408f85d7167631241e583ed08920dac512439b8472021c150805306be01f45148a3b14660f440a080fb1ace004c04f809d073601d41aa8517082528ce5268a451466042453d4a4d949a041408f8b38949b2df40898b1694772a04626811f170528a611c808300fa0a84029835f078a10fc1f583ed0b36175c5468c5b150236044ef46838e161a0a512cc53062e0c146ad48cf878a0faa453c1311b050a8611c808705411f462e786248f9f178c26e4715803a06fc376c06919a6084a348c01b0645195e3e787bb0c6e1f4230ec1f110110a8630e82a10472014c1ae8657023a048403e8a9c8caf2e7c094807d1499186e30d82030a3d1876029835d04720a841a5807d0c3a0bf408e81070232229c5538a3b144a0f2c04c80ff01f60bbc348841508922aac2ee84dd154a1bb42d9870b0e2a195a348ca4707d91876103823900a60d741af82a10c3a01f44678bab149a28a4088812308922c7c5648317175e0f2c04c82ff0bba03fc07d8b350d2118765d6811d0c3928a61ae8bab149a28a4041899494530d746c085dd1b322eba30ec07d15510a8611c805306be28a421f8b0100fa28b41e881411ace03ec07e8013046e027c04e80750736080c209861d054128a65148b01163201f4516ca2d023a041c0908a3896330f440a080fb01fa103c61a8237163128b65918129022a28b2591ca4b02222c72580c07d16022e940948a50960304740908aa294530f141f683eb0b3628a4546cd1102862a34302861d19052a3630c8c8294532c0408e810702320f1403e8a3f151a28a2580c3c5160201f45284b018222048c5918acf151b050467546b186de0e241cd82671aed1a460f887f08cab0bf4108423980a6195411c835700fe1a4232ac23900f208e4029835d06ae195409d8131169e0444549465580a608e4546835d06ae01fc32a86b1129a0444091897f1b0625a232ac65514ef29dc5488115024e28dc6be8a2094ef0444091812914ed1ac65ab86b1152604440918b4f1b062c12358cb8908860f146bc8d67186a1ac45804b89952e04440918b531b062c22358c34b0bba13746c086f517121b0c3584b899146081c108821303ea06d40dc807514b2004c00680150092011c07d8275146e07c40868199048e2882580ca9b0222048c5804b5780fe0bfc5ab894d13e627ec0948d7913e12d5e15c82ff17122d5c5c68d81025232225c6ca91153604546ce83d1146d2e265498d8119212d5e6bc8a9b1b02327a546c35f06ba0d5c54c8c93027604a4645811102462bf2289c36f0b11))) (q (ReplayFast.packedGroup 6 0x136a71fc5910b6d17062e08d249c7b0bd43134e3b85a638e617682a48783009c1e04e378886059a71ac5f907d938ce2cb82870b7938c61438597049d38be2ad85f709ed38b633f80549c57180427b4e29882a0da266ec59519b9389e20f83689c4b1054207427b841e09ec1084e2382d616d22ffc5ff0b11386e1e28e1a9c43012c1994e1f8096006270dc43f081d00ce0198e1a9c3b10cc1b44e1b83c601aa6e5c4c71b95029603280a4849b0a1412645038096033419841c5805a07121fdc04b0daa0fec36f834f0a051b0600686c08dff005418d83328d4f141c285c6a70dfd11ee22f84908183025c07080c088eb11ec23a858887f71b5436886df0d920fec1fb812d071e01d419a81f50906142a70cc15b00e9385e20c8e1586b20da2709c1a5090f11742434d29809634a2708c35b0a560da2707c2fd042538362a184c506d2382e34984da9c130d4c27183ee9c0711cc23c890907d137ee6fd8b0b0106380a703c36f1c0b03341cc4e0392e60d245894e0182d62cea1bcc09f06f137fe222855906d937f62cd838c9b170f142208d8a9bf70d0c5894819828204023fac03506511d563ff83b30fe91d363b382250e8102ae3a680ab015220623a6c74d015a1d526fcc04b066137ce135825b01dd1fc611183168fd700bc19447e587ce1f8e2cd86028fbb0ccc6c740b7816e02c400c42b588fe0c9a155c2b505560abc3ef42b58fba0ad43f242b7846608c46f942ad855a1fc43f182a90fd50ab615687e505621f7a156c2ad056e1f721dac0b9076937de1c38039018537d62fc83f09be70c442fc82d293570d0c607484b8a9a37223b1c0cb00310ede2458334876b168c12943a387460edc3af83b50ec50ede1dd83b710950e8e1d183a707521da23a5c2590b791c3e0df81bb135513663a5874709b21d0a2d2c58b0b4919ee33d870e9be3128c25c84bd0f8d37be1a98ded8b5e16b428d4deb809a0cca6f4c0370175379e04b80ba93c70cf41a1834913c5358e01b80bf017a08c46b14de59bca379c25e84af0f85379e6f287c9096e21926f2c4b9097e12cc3e04de389860d6c3384de18a860da26efc34513510ff6096838f07f9377618881669bb701141984dd9877e0d641a84c3f80ca30fa121cd2d06d1039607282430175375e26281d69bab189c310825b0ade16e26e9c5111ba306c42494dcf87a203f22e4c0191aaa06ac13a45c78b8e17241aa4dcd801a00540d04dcb83f207526c0c02508de3602183c63305be0c1a16ec2dd060d372626584f69b8f17143124dc5878a0d526e1c02500d137062a8851c9b7f183c42c4dbd85ee18a26ddc379188136e614a81d49b6f0fac1f883bd0bae19c437584dc9b6b34fc20582f70c4536ce26584f29b630f142064daf86a613d26d6c3cb07d536ae1a983ea9b5300c40354da7871634da59bc6a10d060184262835100d20ef40018b3701fd03de350868300c213141a8806901ee000c0eb4da58db20f7a6d1c13519d5310627d84f50b8e31026cec25b0db936562c184d49b27133c2668679870a0dfc2c4400b82d6002a1e0c095078219e26c8c53b1b1b131423784db1b0e1a7634e86f49b1717d41f44d8782d606026c1c01d1b03136c65d80689afb008c0344d7388be0cca0e2c0e50389065e0cb80be9ad3132c28f4d63812e09d26b0c45f0b11356e1e783cd11f51ae637986b89a9b06ac0bb4d3d879e0d52624c4c50ce130fe262835096f7117c0d6818b02ed2cee26281d2966f0a540eb4aed81fe312407d45a584f2169253cc26f040917461f683eb0b36171c2c442f18ba20bc431148fd87aa0f4c47dc47308f2162237ecd2b1981068e0d180770df9068e59d8b7b11f623f453c86fd0082068c576802b020a047c59b8c3f013200646808141027a04fc1988333073206b41c0827501ca02f269dc1ad08ce05da2d0c02b070e368405e80c30b4203941274d11872e0e443fc4d0b819a0e72660c4c3198134162cc848095db2bb453c8b3b022e2dea670c07505ee148a66fc201040609d266dc381188533661ba8d8e998f026407f4cbd86aa03fc2e986ae996b0f141f44c8381360e4c1bc4c818a4e136a63fc25b028d31d626381d298e7011c024827498b700ec1ea83d308fe0ca21b2c13f06c9314e621835488b7186422d42ef85de1aba1c4c5fb07120fba628c4cb199131361f780ff18930bbc36e467388fa36820bec41b07bd02960b5817d014a19ca622c1e7006601aa621c4cf188313342c44c39817602f42d1824e986f168412a46cf80c2131c6b6868b0d9d30d64848589099e0d52618c03906492fde27a84f90bea159a5d6c09b06f108e600b819c818b08e412840bf818a003c05f44c9899207525d5c13100e92e361e98588971317ec484835496ff04c46754b5785da1b725a3c26903912cee03f86fc8347068c6184b398bea13ca59accbd0b692c8e14185a304a12c7e01d847d06512c6617885d10c511ba622f849284af1ba412b4afd80762bf258bc36f07312c06265855109e92bf623e832495f3000c0e94aeb8de619d2564c16b03a52aae1918aa98b3e1202553c0450031291e2ed854109b919e6262816b0cf21b3a386c46d19c91c2e0e986a70d9d1c260b8801888ff11dc23f85888e0f0f4461e47038b26117c24046f781be038c13a46e5809601d2371c3c7079211dc2c446e18ba2) (q (ReplayFast.packedGroup 6 0x254a35dc0811e3a020478186d30d06045c21c86a10a56130c26b896f1b02257c74d81d912c21aec18785f900d20b540018f2a8d7725b427e86bb12ea158422c8dbe8e4f0874372421986862a7a0a6c6e5043a0864393814d0eb136562bf8d949edf0d147b6cf6d160e02041a489689edb02047b6811712993db608b8f6b86922a527b4c46509253d9e646841d19293d9619f894c9ec70cdc19f80811ec327d419589e29ebf050403a440d87a205042064e49878e3922761c3c51d853d7610b80749eb710f429983689eb30f440a080fa9cfb050473e43c180ca0f027abc59d04a93d562fc8c469ea70d0c4864f518da61a0c0344f4f868631ea7a6c69d09b53d2e2368d869e9300bc6aa4f4786862e2a774c0651dd13d1623084d50ade12027a1c5b310a93d0619b833d15293cfe19e8a828d4f131c3538c749e7b12bc25e8d869e770e4442440c981920e720ebc16b03ad3c0e21c8e108d271a4c7814f398c1e213a79bc57902ed3cd653f8107149d3cce27583549a2b15cc68a4f31820a047c5a64f2f8c0239b22ffc5f91cd917be2f785fe994b10cc6524435886a3212796c11f16053c7e27383e881d70a2c0754e9b9e3e3cb44ae4d198702026c05e49819a32047c082898092f73a6c4bd810b12c9070e12e80ec8383070c0e0827498af315c29989e0835f17240d782749e5b3c7c091898c9e570a540eb4f2986a60fba467c43f119d3c9e37b8de89b7736bc6dd42c5858a030a792c60109f1346668c89929e471edc3de863d0f512b1e3008ac69e430bac28f4abb9576068a78fc117023a259278ec11f022e25aa78dc11d023e275a78cc1bd1b0d365e2dd85b90b2a0fba00ac0371d7e00540238d968367012c0e0848f03653c5e0ec82391a013c5632f8d0c9cb7396c6c34f1387ae0d52294c52b0a513c4631585290a72326273fc1d91cfd14a6293852919353c3e44c889704e93c360918c4a8d6f1adc5874f0b8b5a1482784c34f07bd3c1e0fa8e0117fd19b62d585ad0cd93c160898b509e07130c29584da9e0311246cc4de9849237a265ac43f19693bbe77783989da307d466b4097812e3b4277fc2e505821b725bec3cb16f9018e1ae80629dfb0d9437242a18a5a0a8277dc17300313be62628bfe9de30d6c7784ef7852e372a77ac2950bae0b4a779c13b00e93bc626185069ddf0dbc05e4247871e04b41fc40bf848e02fa4dec4c713793bb62d885ad08213bae0fc8ee9898e05ac3854c4980ca31226bcc13b1af1196e32d87489dcf04c46804ee59a062512771c1ef05b13b8654e83349dbf0b9c1024edd85fe2e7276dcb1703a13b661b78a3301753b5e2968ec08ce3130c1af86709dab0bac3134ed3891e0cd2768c099028d074654e80c3017a0a140e84ecf8bf22d2a766c5431c1d3b2e0b9846a9d930bf47604ec7836a067a762c41913293b0e22083e89d8307e41084a7984d629e275fc231046a067a75ec433183935ae6b5820e9d7709a40a340d181c2025c0684eb98daa1b7c75c47098e120bb617682049d732994755c4c71d553ade00b81989d6b080c37242098de613141048cbe9d672a7400c42098cee1a6c6c382091591395633f8e549d63004c0368d00828b080c0a280749c4b130c36986f91c2214243058e249d5f34ac3554ead8c1e20ea6f4c0991bd13a361e580fc80c7018c7464e7d87a239f2755c1f90a0d382e1828212998f382c70a4b1d8796331a55dc11d02462b1255ac041005a35522d4c5a9156a045c0928b1c956b16a455a8aba8473003c11c4ea9846208d40d04a4d9d12293407f4ea7820208dc526c09f188528b60338a2d14993a9608e812917253a8e5e88c8b18ea2fea750c5ad0b6204ec2094e9f86a613da74ec5af0b623826025833496fb04c407e4ac789f6382427c4ac1958e04a40928ac0958f2df40918ac69d370444091895a9d330d5c1ac89e6975f10642188bae9d2f2e840928aca9d2b16bc19a4e9383be38aa63ac16b18e93a46279835307d13a3e4b4810312fd3a361e186709cff070c73f4e8b846208cc16b4e89846e08cc07f4ca5884e10f46524e878282085403a4e85813200dc12480c2971b0f545c64e15884e3852741c35309f13a063698e169cff09040cd4e7d8132040273dc45907d939e62fb8dc69cef18046984a2586c2289235dcd130d75039601580e4818300ac0604e13893e384a6fac44d1be91c1e09a87069ceb051417a80749ce700d419143b5850a0ed254ec5b11539075e26381d68497162412581a0818b03140cd4e7187960d52737c5f507d939b61e583ec9cd718046234e698a5a141a733c6ff00310fe61df83f89cc300dc7304af195e2146a732c45f0351398e1e2844307d5398612487090dee37a272fc03500d53976224836c9c930f2447d4c598a7a136a623c3cb07dd04ce14d813301f1278662c8c471c92020c4f04c598686316272dc1930d4502be05780189cb30f8c1aa4c4d81320f2c6268cea9b2300846c84e578b2a16da72ac055000e0602729c37f07c235da728c46d1b35393e18e83bf06ba19c2726c46d064136460de8d909b470f446d14e4b805e0c8a724c34918b1391e21f836c9c8b0dbc1cb4c8189863202721c2c716ad390604c80f88e13013c38446bb8c4e342417582d48d671aec35946758d3619d2127c59d049d1986330828d0b752bae262816b15d6) (ReplayFast.packedGroup 6 0x26a2233c06908cd3e460908f9103d22f1a7c8c11b00d600c456c4f8f9b260d527c0c11f1f013e3621f83ea8dd3003402786e906493e2e261852d0f9d358609181111ac13e067c08b609f1316542de4f878282103a7c2c00d06453e0608981251ac32ca46d18ad890970d4c6ad84f48be30f341e783530c32153442584f50a3617c46b04f7797223712799cd4715b11f561aa8345079e0f3445889a88e1b1c34706435786ae2f741ac8bd50faa296c707c08716c2045c56c8d471e651f561ab8bdd06b2383a1abc3570faa3ddc5ea835b17c2377c6948f7a9efb0d145ea4f7b9a862aa47254f779eee3dec5ed807d023e296a7bdce470a4a1f545ef834b00fa020c52d89a91ada1a2437984db08da3dec5ed812518622b627bdc07d14b60d5c0258333010e2d841e2835508ca374c3728141020a2ca27bbc08716c11f563ea8357979a0d5c5ea8083067e26a23eac7d517ba0d645ea836117c2333470f8b6100fa296c4668b2907963cca7b9c8fb09e51f5670f8b611e56296c3ea8f33823e2f6a3eacf330096387c5b083c501760d545f08bbb099a13941ad8bd5011210fc2ac8bc306662f8c0fc8dd308761f52799cf3317b602ec5f0835b1c8e2f52799cf2b14b6387c08f8b609e57383c74bc0771bbd387e0438bd51c3b01fc6ef4e0f80fa2f5262bc35b01022f0c29b8e1d00fe2d82587c53706b60da2575c5591cb923de04189a891af10fc1e28f3307d92336082846780fa296a0d6c1ad08ce1252162c099058a2c720a8c15105b923162db85bf0ae209742494653918a194c418863d10b9194e31d8653107d2316327864d0c6a20d245fc037049206820e1c26f038522c647d8d42915f27842a28c569113222474b8a4e9113222454f8117161d222608d811f144d21e62fa884a86eb0dd406580a08f4316542dc40f78d0601a400280f68f03120c755477f800616d23abc60107e11d4611d87a08e5708d411b8e1e8e2f099412c8f730e32076c0e740a78e2e08d411b8f5d0032012c0534719846a08c423e819e8e2f0d1401a802f10e6002c01c88770782042c43c43c1846608dc09880f8838f16d40fc814f8d3e083a0a5c20706c6024a053c0a71eed02ee1e28ccc80b718a4333405980b6016400c40a786560ce4132826304b2099c485833b1eba3c3a02bc5491aad002e1b188cd0016081c7ae809280a700ec0f28f72805308cc11b80f900da3552005c8cd040e099412c823504623e0c01a80290016078c0cc8057039d002e7c180411f060f047c188cd040e00a472f81e90176014c0a7825904ca071c01e800b1126220443b889b18820194013854310f20254025888b063a1c34575400b919a099c12c80bb01ce3e0c02581b90296008401e8233046208dc06a87170e5a015438c872b00da19f407c872501ea029c00588be829f02ec7c1814f078321ec19d804b118d02ee01a825904ce08c411b80ba829f00a472f81e91f0600f41198237009601b407c814f0236052a0a7c88110f221dc44d888b063a0d5c1e0414b867622c2029c04b10fe0cec46b402980a600a40298889068e23fa029cf87119a3cac17e88f7040e098c12c8313006a3e0c1b18267046208dc036804b00a6231472f81ed029e02ec466854305fa096411a8267046608c4073814b082a0da436986d51a56353c70781b5033e11b426f8e0d0ea23e04457414f846608c43bf82af0f01052e0a5814f0ead2316119823701f2041c46248f7919a3cac103826304b20c4c7be802911123e0c0258f7a805300a447b833911fd3df67c288cd05fa3e2c7c480291ef93e2646682fd1f0a081c1328259038e21fc7c481bf11b53e2e4668f85040e0994131825904ce3e1c0e38f89037606e47874f89846608c467f4f8780823e0a7c2c03503ce3dca795cf2b10f600a4463833911a13e0e01a8d54805300a45534f8181aa22020eec1dd1cbd3dfe3688e109efb0cdc46b4f73846a08c423e81a09e570d1c46848cd9e563dcc7be48bd824a042c4668c4111793df6040834510f53dce7958081046a08dc7be8f730096006401c834510e6045c43b4f73868a3dca745c6011d153df603d8f2a9ef70cec47b4f79873237e27bbc345111537060ff84cb1b813dd601c80189ee7020419b888a9ee308d411b804b006a00627b7c081068a21ca553c235046e2a9a7b6c235046e00ac5534f5d80823d22795cf2b068a2212795cf49008a0cdc47740bb81de02ea744c1e900d531061e58e88829b31042fd84fa812f3d8c0a680971e563d740408f6c9ebb02041a28f5c9edb0d144a54f5d9a8e047c4f24f2b812e02047ae8f2b1b7d3d7604b814d068a351c01c804b09fa020437f801901322602798c0391d67012c6fc86ff1d653cae1a280979ec6020404b86bb93c6318204bc14d01021aec4a68097151e04144bf409789fa020404b811f13e13c0e09489f08d771aec7b540978072012c1c38da103a20cd418d80969d3711dc26a40ff81320a7407f4e67842a1b9235dc14d1a8e00e4798804b09fa026473340978dd228ec00c8269012e1b920a6cf63010205347b78967022e252a0a6cf6d0a5602047b786bb01d23a6c49e80d70102040c0a68141127d3a6e0408f1d00963a74040811710ee10e470886d30d06370c4af8e9b020a256c0a08dcf1eba340414e8f17013e11fa35dc0811ede3db435d8dbf8686)))) (q (q (ReplayFast.packedGroup 6 0x2cf6477833b1109295623c8c5290c72dc44318b6e94733ca47154a1780760c8a2d4c5a9142e28e451181031495285e50b8d0f1431285e08d8109142d219617385c88e031c044328a3d023e2c82432c8650e0121a67968ac490cb04240898a4e85c3251c53881bd14a908be170822e90c7107420c8b6c8f8f107c6a847c3809e3b4a3dfc7bf1e6a28f23dfc7bf167a047459047bf822204145c044bb8b5616b433344b989722e0459e8109189512e625c8b21022a2e8225cc121020e2d62258c4b11be2129c25f87c4896337c443484ab0f9112be257849d096e12cc3e344af895e129c25587c2895f1efc25f8862894712bc25188610972218a251c4a709462192257c49d095e12cc43444a5897612c443284a510c53e4625b849d0f893e3625e84af09461efa05ac2e50d5d02be05a80ae8ceb05ac33a8d869a7f363c1b78e728a2f0d4c2098d3f0a2e0bd4222862289a7134c1aa49c39386020c7c64f1f9b263c7c3fa4c099b2639ca4e1c9c3069230227c6c1a3068630227c0c5b7150216442794f7f8d4230fc0fc800916753df623180189ef717343104e2988fe0ad42c485a3034119c61aa83bd0ce1060e22685f507e105fe0c1800302fd2f067bd8bc11c52269a7bdcf7b183e06e44ff4f7b837606f44e44f5b87161fd267ac56f19e93c6623181769e27008478c46658cca11522c1c1770b0615f42348f12894b12943e144bb89763d6c3e0849b0f893d6e25a84a910c112ee25d84a1095a1efa196ca9d00320cb4067839c9ea301440774cbd853e1abc04c83d519793cce6c3869d8d3a32fa629cd5b18a53cae27483549e230f141c38f8c9de302640998e609bc700e4690c8fb0649306e6f18f7e93a334844e8808318351a4e3498e109837306c616c3431859179e10180748bcb07a46d4456b8bca15ac2f346b584620a0c13a465d8c7a217a313c65d0c4d16962c586b50b493b0631c863d0f9121be1f98d4a90d720e4435886f10753a5e12e826f01dd39f62398c349cd3012c779809280bf00bc022805e99b33364716c1b91c5306fc1ab4cd993b606ec4d04aef823e045c57748398c1620e24d4c63913511c5e01d871682a309f40a84c838a7e3c42031c31d00c50a862a182a0975f10cc5d748bd822e22f238cc03b0e3103461e68c828087010c0684bcd819a2f32065c0cb19b1232600588c89247029c491470b80ca1c2a1fdc36107f517461a985d09c1f17341aa4c55837200746e186990d0a001c71649dd93ba383c04181a293bb27741a48c549c3f14ac7784e1d89860d847344671863a19c2707c34318a9377e3c08e20989f05ac0dd81c693b3313c4ec834303451ae626186b9198135862c18480838f14c40e34c5789de33925f1c51b15e21f425f0c30513c12f7e2a38e0a97bb160c2b8838c97ab2a0472b8d7493b32f5404189d897b700e41914bd58692313a5e6c403162d21163ae83bb10892f0e1c8853d10912eee293848509860d7c2834b618b0e363a594c86f10d6296e4378a5a90732ca4435886f10712ca631a863d0c5e20f252dc64910e121be327863910dd20e631a862d107121be322886e935318b431b88328d53099c2c3839886af1aa41ab8e0f17a9119e28a81b11ed10d5e2338357068a0cdc4d48bcd005e392c0228e9714b62eec1c180811d6637e471083991466123c12f81c900bd03fe1ea80fe95b3350c0228d731ef50d5e1ab8e1d16c10d5e1ab8b2902063cca1abcddf0b422b645e1846717ba107c1ab807714b6008c7a883688b4300bc04c83870b420b161628c4697870f2c5e18bdf0a562f841a289a906aa13447bd4bc39bbe2f1c5f0853701022f0a5e3c3cb19992eee56c812517b523de3fa8e5f09e20fba46ec8fb19c9236e74f83ec88cf119c6b08bc2919b00bc6a183230b3e118424045238a46147430c856888cf119c354cf2b14b5119e35489a9005e0c8c2338d7d1f022b641c38bda88cf119c5ef88cd17aa150c35489a91a8611b434486f3197e2eea466c8f70d531aa47be808708ce2f7c6b68b610d121b7c37983571bf238841c98483119a2f842618cc108da0c9401c8ad90a5a141c0fa86e50282040c59448cd91ba236c245811f17b60f1421f85d11b891f562a7836c8d530cfc5e6446788ce1aa45948087119a2d82233c7d509962f841a98bd508ce1a0c369835711ba236c5e38bdb1b26362c1908be309ce14cc71483e8978f1aa45948f950226296a3eacbd511b623743ea46a98d522f1c70f8c5717aa021c03e888898af387c5ed84670d061b4c6288be118ae377a70fc4670d061b4c1ab86011e5e34c421f844116c22f545f18c511eb62f826b0c089010235825e3cbc71c3e2d84354811915b135867be89a88d532eec23386890cee39f40a082951992130426581d517c207d40fc86e517862f340448f6288cf1aa45b0846717b63e047c88a5a8d53119c5ed8f8100f2296a233c4671ac23e4c00d800300fa3a240f080bb17aa2f1c5dd8bc317c216d429b8cd10d523b0417e807916c135862338d611f27296c0118f329ac336a456c801f1f25119e2338bdb1ac2296c03c8b611f2e2f1c083811916522b647ccc387189935862338bdb078a237446d8d6116c2045c08e810515b22f1c59483890c02311c1c08c529ac335846988601178d119e2338f951f02296a7cbc1e91cbd3e567be8f9380ee) (q (ReplayFast.packedGroup 6 0x227e4c2834312fd22762268e3491370f9c72542438486370a442ce4b06fe0e146a18045005e0f2474e8aa71ae6162240cc0691a5a378240ac10b022e01fc276481392120faa408ce491d051f5e3eb87db822e042c04384ec8faf0d1408587ad86922d423d1c85d10be191441a479d8aa237223cdc48b1d951e564848d1e8f0f139c1aa45a58c0228e2162c039070e0b122cecd5b199909e613c85a482fb0efc2ed817c84a316741284405880a38123bfc3c51c691d8e1a183568a07140c0a344f9898613e23a5c0f10fe9092e01d847f04951d261a48bb08e332e64378c34317611bb62a48bb08703026c01b82490702030a2cbc34916d10e261a9838919b513b62cb8b1b010613b2373c37f1cf91b2e54085b30f91013e027848f06651a9e2a7851e8ce312140fc86a68c0b166c1b8838c829f053c71145c59b4a1bc22cbc3431641161626287ce8abf0c3c3344527899615447494501870a394a27cc5271b0113b64bb8349164112be3bf8068893b22c41c18e4a81a300e419480d114a9110e58f847d07160e0c45f8c4302e613e42f6858886773bec2c442f585ea17146e387490c0e02ec3024339851a16e2168c597050e094a067c0cf0ec508de7bd8d1309ed08ae0f4860111b5089e10d8081044e022410d4227844e086c460891e845308cc11b83d11031089e10d8089010a002c1a4888e811f089c04780891145023e0478f711ec6240a113c00b011a3dba10dcf5d0435089641c8b29108108867278680843723cc1a48884839b15d43a5419986760204114822712461c5c1138229014e0cec491855b125209642ba85b904c6160419c8623123e15ec11281a303be0204110819904ca073446c81bd0f2a1e6c3cc85010c721e1c10d878c844b0cec1198231044a08ac1554235888604ec6c44229844e066419d807b010a025c464422781120cea110c88f0aba226a0ccc33b06720664492800b0442024444e4221867206641a2892483330cec04083390676157c12c85750b7216042ae89330af6161411a8231045208842578481011e00ec45681990646076448084d506aa0f84094892c84430ce419d855d0abe08a42c0826504b208cc11882270442073450b87e505a20ab448042298672227419d822906720cec4998235046208dc24e81bd11be023c456803b033207644808123117604a46fb892c893b0ce419d855f127609642ba85b9044a08ac3c888c70f310cee37380830ce20ce419d891312660d0444e433b84c6160419c86e706761564311879d04ca0964365831906d6020c0e7849d0dda1c64687449d84b20994373833b0106073c13185590d960c642ba85b9067215ec3ce8233046212bc27784ed05a20ab410288e303f21272376c2590aea16e44688937060a1eb2365c0870dcd195e3d686570c661914325885c86770cec3738671121e24bc1a08083113519c619c857b1c410cee3d186e70672020c19d88730af622a471088a086771b9c19c826501061bb43ce852504b219c444e888103f215ec0e7833b112e388426d888b0dd61b2c5dd4671867216042c284d50f3a14946b6868100c215ec71087d70fb619c448547db868233540fc88e48faf244c1a089328f4701f4373479d8dce020c44283390af623cc1a08e2111dd129e6b68cbb198112763ce849d094e1f6c27788128f3b1f5c40a84ef09662042373c3390af6029c71089031eba312a366ce1308bb117437386cd08e11bb626284c311d90ac611982310f3a0ac43d143398672227c37688d5123d1bb644f8f5d06721bb444788d580f2002a376cf83068e1bb244fc07d067121fe473834311d51c5645183431151155e757820e867711b4132826304b2099c787846f11fe21fa19cc52504ca096411a823106720cec1b185570a9e23d4479889f11c213146c088d51eba314c0e7801d00d21a2401d86f316f2067a19dcf5d06720cec49187151182221447988e1167a3644395803b11a92306042800a8e2b0ce419d89230a4a314c48f88a311ce23c400e84c50aaa01a46c08d5312521a2446c85dd0de600ec0d184db03b211b4754433b8aa2029c47843398a4a099412c82070672135c2a780a7123e3d740e78d5106761bb6025834112050cee0df80a71146081c38c8d5511b200e44598ed1114601d404981310216230219cc5251be21c547ae85850aea0cec376848100761cac48a888b0672223a48ac341068e240a376c33b04b2099410381cf0dda23fe01d8ebe8ddb09641328207039e343c0f7879308de23641a3887e867709641328207039e08cc11888971152247c475801d098a354c2eb833b12161cac01d80391a1e07bc1ab88b70dda1e2411d82fb05a223fa463c6510f191c5612c85750aa616e4103858504ca098c7ae81cf0e2a00ec2408d0f03de1e4c3cc836b010e1e4418c878d0966194449b47159eba37c439583250e2a131444088eb0682239238acf5d0aa614942368715112e360c454471588da1cac7ae8525010e0c8c769871511430d04450471586821c5448a8305118d3b4e439887b023e136c44986f5070e1a2c6be88769be3081c1328259125e3d740e7889b1be200ec3958341121d37c649781bf04b215d449185530b72081c2c2848103de1e4c25987989aa3029c447854f1135343e716826504c609641338f0f037621fa629c88f0aae2212625c33f111d) (ReplayFast.packedGroup 6 0xaf60de8bc4812b023c556808306822552047c337057a2a5a014c09500520204044808f03c21812014c7ff00fa00a2158ccd9138500a63ff85e5199a01e40188afd09960cdc19580770396286c61882b10a9a37b4402861900520cac2658805199a173c239803107ae161c04d89290032012462b42b18346132c18b80af0f1a13bc2788e830f5e0ac43e840af815e068a50dcea71d5227d23e8cccd099637b469b88050b3a1f423ffcf41010602fe19e8cda816716cc3ff40af97c23b745b6401582e600dc00a8efb033e02bc05980be812b025403d80890102181619b8f64812b025403e8f9700f2286c66684cb1d5e18143fa4eaf899637b419b8035199a112c014c02911f93aa675389c70376269269bc7f509e6166c2e3860698af2a34037851c9437315c72f46758b0600641bb80a0812b132c754854f199a3abc04a8ccb03d619d404388888ceb021c2a784cb01063334757809509e617dc66582cb039619d41a0894f1433046c4a04675943634dc50c8a2b0a8e0c143d540958996153c6f68083199a153c265846d1d5e0c7419e835714e2289c4a98a630372009c763803f00ca19d404a8a3c9d8f23f419f88729d5f11f458f86058c0a13ca754c337152a3aa419b802f14420c9426583551146229447e8a37020601fc5244ea986822532047c3370656023a753ce2d182a06f45df4e859c5a0b82047c08f00f63a14580cdc1010a16bc5804e8581122a5a741c269151a2bc2740c8bb056939f66be89609cf702641038227007607641248e271df611dc6e64e5b88fa2052729c9b3025226e2724c1130fb538d63ed8e2708ee30c26ebc1af11d902e605c819e8567026477d8e26825738bc5d840038d0601a400186a11a56340c6eb82b3025538be34186a1095d38a618481669c4f03fc6d38e848d6f1adc0928f0c902b180440a429d879600ec0ec8f171a0203f423b8017013e0a747144c4d870e0b146264e2580762d1a709c62b08b122fe1c388bb117d38160f28f249bef369c1914d2d8a9a34b26f8c29d01f937be1bf8b1e9bb30f147c74d3d899e34f26e4c8fb1b41371e1e483549b6b0e1c6fa4cf999f219ba6d4c4cb185d36966ec8e809b2300e44304d8f80fe360e08f8bf89a930f2c79783ed09d635245764d63813e040230fc61f0a3d357e1e28d651eed34de0df8d369aa306fc7664d4188662fe269bc1bb12bd02fe05f8d629a6707bc3fe4d2d89962ce2349c4390d252f865f089d10602270a691c4391c19347e3fa8f5b1a6d343e0fc8b3a99db31443804cdb867e254a667c345129d2f8617e8be09987388c4dc4cbb951e312a2f6c5510bd931ce08684ec8bdb077c2f68dc898a7171c1eb4c4b822613b2203cd2b187e32fc68183bd08da175c19485011abd07de2038a3882571a846958d0301ee30fc59d8dd707ba07dc0954ba7975e2e9a617c1eb09e90d365ee8328830300241a68f4d030130b61a18ba08ddb150c37642a38baa0a8a5fcc3371e8d2ec637c8eaa968f28a4192832308ee1e5259ec5af1e15116e22d841286f30f1c1bf8378832f36a41c381971b412ca654784ec96032c043ce81ff1b8233342ce85c7151a23ec137825d04d20f4c50e414f83f206e40a74b21833a066c0b985a30b112c6e04c8f7495f30d0c5034aab9556350a382c5a30e092bbe266835495830f546bb45138b3e144a553c3b702ed2a1e1f382d894f739ac6264a5b85e202ec6844a4d859607c2522c37f07d528e63e88e0f0c49288e6f28a8d096128760a388ec930b254c092896e92ef28340dd89ac853325dc082829892ef34cc27646e986621ba419746b3862219ba189c2cb062508fe12f8a86845f08fc359822e91b30b2c3f8468f814e2362225c44b03450a26144868f031e2d1a13cc0ad04f124ee1368318926f097c13781ce881f363c066840e92670d4c6da480d8a962032497c1e9158d243e0ef8e2e8c7b18f4487462785d6189a202c3730809196e175865a925b14ac71249299bde333a052c193014924561e38e7a92270194775401580920052487c52514b5025e0a4809692170d4c753490186a6293247ac2e71e4123ce0ac8074862b097418a44d38b4609520cac3cf09a506260c48195003123c612f8d2291df28dc510810f1521203629f8533185d04d609a8dce8d4f132c353480799920e6235fc54518590ee61dc86bf023a048408c8a22900b2384546851a90030cfc635464d8b5e16ac258463b879e11d225ec8070c76200431a87fe895712f425588048c7718ec326880c900f201c40586370ff921862ce83248f833e443e084ab10c11fde7848a4680bb01746a043b995821afc50c812714950eae1d583ad07721fda46fcb6f08562db235fc6bf15de237c53d46bf9582291233dc3d11f0d15ae57c8068845b15ac33d822c8d1f0a2410f83128b830d64713412b8b8204ac34786be91db31cc03a48eb87da03c23d0c28d0f4123960af8cc291c70acc4f048e18a3606c428f48df8236048450e41ad835a006246dce5b1c45235626184c517f1231e3448dc2902b079427d47db902a25fc04387da8dc736846768a290dc51f6e3eb87db130122b630088ac918305a476348bf9b420e0423f48bb8792171c1f748ad9c560e2451c48a18276059a221c1e5088520561a189848fb7351c4ad464590aa215c322882e8faf1f5c08587db102a))) (q (q (ReplayFast.packedGroup 6 0x3a740478ce4813700d41e983d507a2347c04d83b7146630e4403446b899637b46668035011e0ca4279859b1bda0f543038b8d0c36122c23586dd0a3a005c03880f88a0710cc762417f80ae333405384cb0aa237b40f08e9f0b8e13d42cc8607160205fc1eb83711ce505fe2658ded014e023a02bc17f06ae17b402b817f0692269214fc5ed0d7505fe02b85ed00521aec02b85ed02fe0a7c4a68a95037a140c2f6852703962f1c02b8a37114a2534451804b199a02ec6a383c9078e2a4c51088fb1a5a272c54d8ecb084203643dc84591c3238e428883351466101439680f50e49140e02b81a3053e05fc5e38a37114a228c66683c9078e23ec6d0810d14410a7e01280690bda015c0bf8bc7004a0a7c2938a1b0a06180426586891a9e1a6c3c58ced0f5a06644738f4b09e51eb666683c707923a7402586010a4e015c2f688fb1a8e272c292820f03ea1b94049815b080a042c1f883b7070a1eba3c5cd4702162c1a37dcced1829140e3d6897e853f015c0bf85ed0a06286c2f68503039633341e383c91d3a015c0d18bc7012621bc676829f033223ec6d087c0853f140c3e880bb00ae068c5e38bc504060a7c0f5878b0f2e151c37d4ced8692271a437cbc700ae04445a8417f8bda015c0bf8da88f7b1eec31987bc82ff17b402b886f13e205fc106c11312fd05fe2f6805719da286c0e5886f138e27d44478c2f03ea08342f6805702fe27c25e2c6e51ad204e451c420d841a2f12437c34910dd315e0fa8e18985f012c5d58092978b132c74e808f199a13cc2fe85f7171a3e0424584a482ff009403486890d36353c66683d50096015c2f681a301262eac0fa82030d5e07ac62b878b02fe2f14106c5251aad05fe2658c2f041a13d423682a902fd30be74e84cb0436023c617486f80ae321c6b686891a9e3c146768057182a321c48f8e9d009617b40e58a1b099631440478c8f1b92024c5d581f50406335c106852505f613cc2fb8e7910de11447918c9a9b93015c4944dc186922532676c05719da17b46d4cf6b129933b602b85ed19da27c4042811f132133b602b834919d93646202835499db321c63bc08518d3047c5cb49cb8996272a02bc5ed068a00a402b8bdf93c627a202bc057168b029c74e8ccd1a520f241e3890911f60e1419049cb89e618046d445038aa22f1c0ff8bdf010a1b946b482f70a05015e02b876293630d1c1ab40578bda015c4c1c34506970d0c4ff4057968a28d402b8345068617b41f98df91c4234ec1968125007225ba02bcb45146a17b402b8345140e3a7405381251b2225ba02bcb45146a17b41a38c690856260c73481f500ae26c401280690d121a0c34d86770da62b241a58f3d06d1260e4e5805703ea1b9404981310226260a634c08517be047c4ca4bf3871e0fda5efc4cb0aa207fc372851f081237e25a2c3450bda36fa553c5b31f02114442a4a358bda00a4486c9e3068a27a22f6c077154e243451a8f6d0bd928d651a8b45029216a25a2ceaf12192a9e763890c946b243403f88c90bd9243648680291506240c4828a35178e333459f83c9078e042c6e48af4946b00a44868a8318ba01fc08f8b848f871f0c553490d921a1d8a50fc02315a5243603b890c8bdb28d42658355110a17b46e0490d921a029c50f8a35805e3aa250fc90d0102132c72583551bf2013c1b88cda921b01fc4868343017633b2486c0291d4e01fc5fc8a1f146a029c2658d8f17be2d144868c6b06aa040c1e483c71bc62bea5efcdc30d061b4c344869b1a9e00942a481bb17be385463b8bf318d23d2c6964a35810226aa50fca3502122a146a38103143d3a9e76684cb1d4e2f1c014834315123b4608f8c6a9d9b01fc2658ea717f13b2e54a85b315353b1e4428ccc9d5f132c753c0451e923a9c1aa4ea99d3a2182753cd431d3a23f2742c02b1a7137de69d83349bcf0d0c52745ed808a392c6a184730662013c74e836f0a2617b466d4dc1808a132c0178e4b1a860d5423c833106e20e3454e8a33073230e612f8c3897930d5c1a18bc89ab70d0c5fa46058c0a0f5c1b987c28d7f152435f4d3783d613ea66dccfb00be072412f839898e30d0c6384cd9868631aa65ec3431511037e01b824901be379a62bccbd0d6d2f16535812515c9161e2c389529603132c2f88354943b00940118ad4916311f470247c18fae044455c4029866e1f040148ccd07920f1c19e8921123e22c23e8c1eb10f11f0619b833f1ec11ebe45a88b30b111ade0988e40805300a419b87ae86ef0cdc3e88c1480530ddc26b8337065600a411387c1182a2c0450e81df18621ada50ec55103fe132c6f68dc10b3a023c7418a8d04de09740428a1c8f831f0419b84d7005224a609481a28f830ddc113832b0f82077c58047ff807237da3e0c37709ae00a419b8341138e047c3e047d18682271a3e0c07f16d91ebe19e8c8686ef081c26b8337065600a403387af067a2bf41ab8dc30d0e1b641bb83df867e27d21bbcccd077a321c26583770fd613d4279837b03d6175c2fb83df085a326a1bbcf5d008200bc66684730f8224a41bb47c1899633347ae8ded100a173c6ad88fd07ad1ebe26b802900ce132c19b8199067a248419f89f51a8601fc04787008c0b0f5c2c1837786ee00622c3ce850376250a04dc09b01320f5a04acf8d0f81023e47e8354805300a4047807d0129) (ReplayFast.packedGroup 6 0x2a40d2807f0c5638fc0ac8855044a11cc0af8ce710a236843b387b7096a283406c8b12834b00a42128153045615143158d13066e1cb4306860f015218442d3860700fe05663158e3f10aa08940ac815f062a339c3c2876709261edc063827f10a612a40d284891262095a054c62b0bfa16dc1538855044a0b24160815902be208441587850ece02a413b858b045d151611584250c5600a4146845900521094115828d0c561d2c2e786dc8a6718ac42b872d0b3618b43c58854852731ec1a389ec851b18ac42b872d0b3618b453e88548457054c31580290869054e04284250c5600a429981530c1e116439641538a660214115862b00520a346898459084a054c14985fb055318ac2db4153884a029c31581530527089411187fc82a7181c68a85ab1a1a16442dd86610b122084149882f0b961d9c41582a902a62e0a146c029010a14cc212862b08b218ac396859b0c1608fc14686bf0c8914ce042822b084a18ac01485330a8a22bc5d983011c261aec689879d02f718ac31e8d0d198a19841ab8f23103605ec41684f10fd91e7625e82250c56236235dc4250c561e7476a86ba8f3b151429984250c56110c0908ca90f1618d442f864110b918d6317863510b51e2e3d0833908f23a423aac47909e51d2e31587419cae2a04190472d8c56216476a8d130d751c962fd83e70b6e211c1d9886c8dbb059404d459b8c56166a35fc62b0446166e2cd86bb9baa147a33ac45109791976111844388861974419422b810a08ac315802903be08dc21286bb08b219d235dc085045618ac22b842503be1ff2322c3390b7611e427d422b8c5600a429985450d761afc5d989350c8a08ac5ae8105155d1afe03d86bb005215142998bb3155e047c65446bb8a6605240148545010a2eca34dc1f91c5e3612322c207044e077c322467583be180474f862b07d208fc3d0859a8c8b18047358e2b09f624542cf8c428b9f3dec31085cf06a90a8e1518b828457116411543fd862e2f8441743fb8096183c1ac84250da219141fd86c903ea120c37283fd066919a622c8f2e8a17081c0fc850b1c7a20ec18a86688ce32fec5e8850983f21422334c20703f23b7c40b46579c5e1be2327ca5d1c46295a322c04b0a6610941b0860f0daa1b441fd86df0d92120c5128335069e2fca285c8171daa203a284c4c71c46142c284454b8f563b043e644358a9619143278c1487570eac21a43f590b21e141fa88488ca71f8415787e8844b194c11286570ca218fc4364657844a194c41d8637106d193e29a8c988387070c67446499916106c649464786a60f241e3847509e5191629785471831152e2a586bf0a6630aa277c4ef06a918f672b8b1e8c3f080c30f45ed9d3a3bf214cce2d12ed0a260338298843f087c14445b19d1622b2225ca810bd9110e324844a80a7014c22145138b62144a2c7c35b1259029601380a4845b163c116463b8a6219c231cc3531e3d148e01485228c6700a45fb456b898a15aa303c5710afa181a30dc26104e2073a2f3cbf9170910f60b283ec886b1d543a0405780ae10f42f38435172908fe42a823f10ad18161e6863a8bdb3434671819a80af015c7b38b9c8bcf10a420d8b92887b10f45d78425173d10c62f3841b0862304a2f3cc1d084a30422efce330cd1168e43184271d79166e42c88570c6620ba2c1c2ab034515460078eb6847f18b442c4127824e068a075c23f01d50dd61ba80188a4f0a7c75a451f8c8a147c42d864f1065147e32486470c8220c2225c62f0c8e20d217bc13f0bcd0bce3d189a910b618cc41842e58b623a52014cafd00510a8e17f882e853f0bdc179851e824f0a7c548812714410a7e0948123160508963298cef10aa18e4417409b90720894435863d0c8220fa02bcca5174d00a604d8029053e015c2258ccd0792132c73882a30bca07a43008f2505020a9416bc28104b60b9468382d885030b5c16a82811a0d0a8e02b80350136068c2f6844b0a4e286c0e58ccd078e0f242658e711d3a01e43958d4711f60a8c69687f5015e0c5c1c2825519fd149e10382270a4d112e02b8f970aa2015c04d80790895154602b8ccd07a60f540258e9d1f0623722a6cded11fa333204dca35168a026a293cccd0176132c2a881e10f3a37b443c8b8909162f8a04dc0571f2e026a277c5d50d5d026e2f6809b09de268404d85ed00ae269c03c8121130d13be4d8809b80ae3e5c04d8a3489730d0c4f4446b868e2fd204dc05701363a74053852682ff0d0c4e6409b80ae012c25c817f199a17b404d81cb006a18142b785cf0b8e01e422987c709de11ac5e082b1062e16dc2a687a30bbe26a442d454d941e06ec4e844ef88a61f1c235831709de1ea45f0899c88d7132c2a6861b1875026e02b8e9d009612e40bf8ccd014e17b426583d300f2114c3e381cb08d6023c2a687f5013603a41c685a30b062f041588121024e25722c1c3170f521ccc3cf8be101522572293c03510c113be3de87a88973015c01a80a71d3a218402b80350096149c66686050972160c3a584ef1cbd160e02b8ccd0a4e012c01a86050b9e132c47085830cea033c6fc44b980ae3334293804b006a18142ea85c70b9e17b40bf81cb00f2114c3e3859b0a9a0c5c5ea84b9037a1e9432b88e30f75166e01a8ccd009618142e784cb11c2146c2c1832d1bf1149e02b80a70996)) (q (ReplayFast.packedGroup 6 0x3a414687470eb21fc41f7866307d5074651487f508ee242401a81d1175a3a021d0c04b0396286c3d983a703a20cd43da870307421f221d3c0e9051a1cda1cfc08d01820c540d2845308460ce601a8ce51ce6012c6fc8e211ae60cb4554818b0ff906964f181a486370cfc630431580ee0302160c3a70ee9030604980c1011a0c041608a9514922a4429e841d08a60b2c72542c181820c04160853d172e047c64343019c960dfc6a1859f110a3d7474e8d7703c10b06060808d1c96114c16082cb808a1ff46fc81e119f60dbc54e804f00be32cc66d42c18846105c5c941a587be3182060c0930182392c0d282779e7e2a52110cb071686040c7388b50834b0e1c0d2833d0bce045c57a41a5972e045c58340c1811a03042298e45034a105c1108a9517862a0a110ce45034a105c2298c690a7a212408f83910bcd0696643853d04ed0306229802f011a08840d284170596030454a8a830a7a0e44421884901920e5c1ce87670ae6097c1d985bd10a9030616087fd108607c412480c1073a0e7c42442cb811a069420b845305962a5429e8d32859702340d2841708a607bc3fe82c18a7a31a20d2c453190e14f40d280c9153a02f2110c4530582105c11082ca859f049458342cb952a288429e837d10850b062298c8717262c0c29e81a50846035c06487668443018408f85e7158a2d946be84c504410a8e1678582853300cc09081a28527175c736428d81b6035c4b4427f81aa315213bc4530349095e3b083bb109906965c98c5d08463cea046c08d034a0d0c612421f83de1e5a0d2c1a5068602320d2c08d034a087a11fcb430f35069603f81a4846f34ec196422f99ca39cc710845f155108ae74e804b006a002c6728e731bf238846b9859f153a0cb41b783990902061c18d825f168e16f422987c710aa12fc3db41a5811a06941a18cae834b02340d282238686087e1a28a06834b02340d2817b03c300bc75941a582f60d0c017804506620ccc1968a9d05ca150c0058ba9087206941ab8b4708a61ff4659818b00be33ec3f541a5808a0ccc245802f02f22aaa0bdc33718e1054e54e8eee815303c4289408d9922323c04680a902a505662fc8a2900760c4444e8df5089a0f241e389090cde11fc0b98e3319e2067a0a9cc1315262ff46478c9309f22f4c01d853d03f238bc66a86f913e62eec62f8df919721bfc196408d991e0234054c077069227ca046cc9118262a4c0548c8f0a7a054c5e981bb08de02320a9c03b123a246c5a340a9815232146098c91191e14f40a9815917a633dc237880319ca07ca0acc03b0b8e182467989d482a7175c6098c8f0a7a05645e9846f09be1bbc0c98c8f17a611bc0a9807713e63c4c5fe41598bae304c647815900662a4c0bd807f13e505ee29e801d1aa613145fe40a9990a304c6488c8f0a7a325405489d90bc620240bd8bd303e606ec23787cb10ce072c045821f08a633e20bdc0a9190a05ec6098c91191e14f44ec85e31012069403f89f3037e1f2c0c78ce4834b304c6488c8f0a7a27642f1861c82f732144ec81211729054e0a98c1282bf07d40258e18815332446428c13191e14f4054815900662a4c03f89f30682335462f81f5185e044c5a7415980662a4c08f8b9482a72a4c23781bb0a7a0236012808c815332446478bd308de304c0dd853d015227cc010808c8153323c56c833d18bd02367998bfc80af18ac0148057086a0234048c60f045502360468057015210840148c99183218ac21a85330c02068c17f882f0cc23d0a046c0290c56015c21a80a9011a183c1b0872d083618ac2188029086a024411b880a812318ac014809103460bfc2858bfa81230794338408d805218ac02b84350152192404680290c92326431587fd09d62a9a046c0290c5610d4146405780f600a431580571a2602a4048808d0c1e108430081a3005218ac689872d0a5e02145cb830102f6054c41a408d80522a642108601034600a4046811d17350236046866102a7088c25e4091805218ac048860f02a614bc11741538152321c63b8a94812300a431580571a2602a454c8c8b0c9205640148c8b0122047c5cd4091811a198425e408d8052326431582250c7a33140488bd71e4606f44fc4057840e089c054862b0052054c0f0808d09ee057c2148057119618e20afc4fb08f218ac11b815f0b360ce411f415f89f611e43158237034a110c19c863482a700a40a9860f02be08ae210872c82bf08ac0a98207044e02a431580290a5e24840af422b82a6183c3158029045608be6a5872c8457054c30780a9005214bc6438a95083605640d2c62b046e13ec221885f08f2190419c885c82a7054c21080290d7e1ff20a9c0290152249c10382270c56054c0afc15f1b26395c27b84210a3e3b5432e415f9c063a420a9c0a900522a64645864902a605660ef892882a718ac014823709f6110c23c8339097902a6054862b08b202a4014862b0a8a344c11581530c1e05843bc872508a1054e054854502a6226c31584510151054e054815b02ca0cdc014862b0a8a344c115815308a217ec1f383e30b6e2c7c0e582930a961b9414c8e590f0e30ac23384a4815300a4212822b0e5a183c31585451a26054c054815907fa0c5c1518b7682b318ac2fe85b7044a0b2c3fe40a980521094115872d0c1e184430685a7066e18ac2a28d1302a6) (ReplayFast.packedGroup 6 0x29400182b3014a000c0a880a50006031c0468359083e170412186d30d06030c0e58247032e2f92061c0c31ada284a061c44d02b2030a063c003014a034c0528003018e05961a18ca6818f02940b280c7011a082c08f86ec841710641ac8e170daa1b446a786c9043e0a3456c416580fe031a069c3431559031e00180a5018e034c046809302a20d641b486d30daa1a0c6a782bb009627740948955155a06fc0f8820f18ae1ff2063c093014a000c06381518a9203761a28a0a818f0a9c06980a50006082c0518039018e092416740c78292072c12387b702c2056c0b287370ef61eac063827d02a21b1c34680dc84170294046835901a60da436886c90daa1b7c6a786d30d421a0c0a482a70006082c15d83591c421e0411e42bb954235b4500423d9bf20e3c1ac83bf043e0fe41fb81f504790ace1a28954848f38b43878a0a847b0b8c108827b05ba1b14388823d0b861322105ca65180e049457140d3814a107c046400381a601dc00140d3811a029400180d300f2082c5fc4001800200146d2420b866e109c1ac8ce508da383423589b4832f11343db40dd868a0372069c00301a608ba0aacc05068e26e2069c00304160aec04680a506b2107c12383591bc21b546a786d70d2a1c34019854305660bf432a81f50dca04b40aa811901a6065c5708d5112c1091e386824685770294001820b0f8e150c2298338856726cc1a38bec848f165c4c4420b80f2000e05282470442000c1058ad8851b07d47108df9005e083c0da805f08a633ec3fe832703160cb2123c247000602942a1808d06b20cdc14682b317f2109c08f824310322f2c011810515a60ade2d08b2485670a3456c8002851b02941238003011a082c5fc85431c2a1b4c08e8359084e20640828023000a047c19b800b005e010414682b70a8638543698683023a0d642138819020a1a84011833711aa0acc66384af08da368457f42b78d421a0c01782b30ad6101c0fa8b3c85672b6c59582c517d50a364838af716820acc619420b80060294123800b005e150c0468df91d3a388420f81e1065a2d1c229820a848f01fc0014221866e32f2001c003012506266a3815f868625ba001c0a500060d141a18a0e80070294046800302be062210fcdf9048e1b920c4c5430396030410f415f86b20d140af841f089a150c12188190ffa008c0f98db512bd057e2a18359083e090c6f08819134e1b4c00283bf187e267a001c0a500060cdc4864003814a150c0468003089a056420f80c383e21ff2001c0a50a8602341ac80c3082a37840018189129e2a7c0df86d51a9e057c1074189882a000c1ac84151bc21b4c1df81890d4230fc004815f1675000e1ac8de10da61a0c6be81490a8601a400280031ada26e41ac8de10da61a0c6be81490a8601a400280031ada04a408987db1366220c4408ef11cf9030e01d80a5011a150c1ac80c3199e10641df8e170e421b4c61f818994c60d1c4a240c38a860d644c18419077e385c39088190ffa1b4c00e8683187e012c6fc8a9d0312030c73e41d19b8635f456b40c19c5a161a052c0a5018201dc0e8420d86de376a0e8c9f70692325a060c0a5018202940e88a971912047c5cc420b8ffa0b2c0c587ea83a3029464b807f069227da0e1c295062234ba060c0c1192e0d2418089f68183318c19e8c96814b030411080a5038601e429e89f5063614f415081d10076248448f8b4683a30a8429e8a9503a2321c494804b190e248448f803b0492030c1db8e271e09074629e828c8387030403c8221038606920acc2b70622113433681588387074405282210182082c10688a3152a2a6c452894d037e11343718a2101b207c43cb81c30e8d08360608221014a0744105820d13f62244447844d0dc625a409181a2841b030411080a503a2082c10683491935083601d872b1d3a068c22686e3041a048c583420d834633540fa8c2f0f81082e10589fb1122223c0ac420b9d3a0d2415d41d1814a0884060808d041608340d181d11e0625320e8c08d018208840e880a4841b08340e8c34903a10b3e0618df8841b00ec4a68891111e27c41df804b024a25a412489b701860cd424182cf13f2122c713820c859f0d847bf8bb081872a7476c80c2841708840d241d1993627d454a8c871ada1a243798677041631840e881290346092418883a103ea2ffc2628d031dea0752105cd6d0d02018418a40a58442030404682cf0a7a326c03c853d06ae27d450d81cb152a35b434486850cee0e7c05283a703e6012c5ff8e0103ea082c479878c874f0c4415785f91c663b8a052c67f13ea0084630831d007e01546a38b07014a2ffa1cfc53d06ae321c1cf853d13ea2a546b686890cee3c1c1d0ca95185e3c121cfc53d13ea2a546b6868100c2318418acef91c9d0b3e06080790442286c0e5821e8577326c48f8158855f11342fc86b2853315cc6b0428d83a22a52110c07f018107461678c86818302340608315034a074429e82a1123e24845cb8e73051a0dfc1c2838704410a365cb8423190e0a6422989f5172e036c0e58a1b0e66012c0748cfb1bee02da0e8c31503a22e5c1a4899083a3030418a839f03a20e1c074828d074200cc0d182fd0eb21c143a782bb055e1ddc77f87528743072c50d83a683a303043fa839f062a069401a8e9d0e560e84514803308ee068c48482fd03a2))))) (q (q (q (ReplayFast.packedGroup 6 0x23426b836303a2028c0b682ed0296019c103808d06c604ec73481f502aa35f43eb868307a2163a0aac42b068a055447c8960869b0d1421242b985720d141ad84248573052c051816d066e02341a28543040e0d8c40c82431bc2006c01186d30daa34ac6a786df069a0d3c26d84dd0b1a175c1ee823d1d3a1cac22e81f5042210c415c83a113bd117602580671cd2386422e8c2f07861f6a22ec9fd1b3e25b2218c0a3066e02342a1820f1c3e127c36643a1935a25cc45f8a02869b028c046816d1bc21b4c40c800500c20d1460d8c3f137d052e051816d00ce052a11ec9671a8e27920b6c16d066e0d1425c4223883e088a0e8c437038f158c045416d86863a741a2808d0146150c26b8df902da34a444b8953045e00d46728e73168e26ec236851313fe32fc0ca86f30742281a0b6c34512a60d14051808d00f233942368a0d132e26ec1ad8d22825b0e642028a4481a3388411e8a3b1ebd030e65f8d030b1a343c755816d014f1174243408d811a0d14096833715fa0d1404689a3014602341a289e903760d8c01489ed01a226d2046c0c3011a0d140538363005200d47598e9d038e30246e241c795fa0d8c014842500f20d8c014848d006a028c0ad842b161e1b4c36a86a11a9e3a240e38e23130e3b244d041c7931204844d9415b840e269c4ff8bc1137203460b581c6811b029c1a2843115fa0d8c05182070126028c10380d102b60d8c04640d181a214cc25a83630052123405182070a760d346df81d10d061b4c1b4835915f1074672481d08a770d8c6bf80a28a6714ec068c0a306c600a41038e6901a2388451d853281a334f474e80d08a670c84285cbdd1ba1123605185370a922832176c6570a650a4e70c88f3044906c629b8d6b161d060e53c8074826f036c285408d826e388474e8d9306aa0e144848d47011a123414986e504be351209bce211d3a351c1b180290096028c1038eb3001e02343728e19026e060c45d83f10eae0f1c20285670bf607ac47d8dba811b00a42338dd1147606c42b88633040a0bb40f5825b05ce1804046453b86c600a4798415b86c600a4051820702b514ce1ad85371bbd0a1e14382748a3f04143ed450b81b22b3a281cda312cd12d621584b4822304443ed410d92f624fc086893c851b0d6c1ac8c268147028c14644ef862e2f843ac415b809639a41e2835508ce0cd41c98e9d1b26295462180931b1617ec73b85671a6d04de3728093026e056c14983ea825b0cdc4f540a380f60d14096834b1b7e02140518343132e062608b896e8147028c0c444c995fa269a25ac41f13f912a611d873a891309bc75d429386fe3de211fc2931aa506ae1f782e5121104b6096828c806300c472081ab1a71055e15a847f071608fc6d341538dca04dc0ab8152890329d41fd8a6e871f0f641b1838e8853036c06c8abe87f3119c77041af94f2012c74e820504ba06c40d741538072054a0d7c335153a06ba1a6c04b175604c453c83f90852374451d81b105da03e4007834c8853012c19a8407953a0e641e980fa87f31adc58d81ab83560bb21d4c3630a4a14fc045438f8866237a1a3c3630a4a2034045412d868a04b403d8337129602146c1412d80f60d141d4812d1b7e02141ec8980825b02140968347023e12021a3ca19127904b602581ff00ea050409e812d010a3a7458d8347071e39ec1ddcd3b07760cd21c7c11f025226321a3cb1b0a060d8c0148951128210a41ac83690da21b24090834712920e3c73d87c287530d1404283a907f20f642d443f9844e02141ec83f91302255a1fcc0851d3a0f641b18f31080e26044aa809712810ea61a283f907511206228894087f302141fc8dbf08d70f6478e8451824a25721d4c08507b20ea41dc444381ee1f6a000ce170da61a0c00044318686282a214c9550a76254a212c343141910660ef85f70ab6177c16c4415824a25c218ac5d30629101e69e80d181a20e0c6f143f980963a7473d83a71635031e06d80c6873f11e41cf43f78d5e174c27743df9a7a03445778da6877700e476d43a980961bfc58d43a79a7638821d0c6d51c2d0e7e621808e86eb2f346fc434786b210641fc4339867e2a2218dc4190e42369218ac5d506a90c361218bcf0486287c40c430980522b62180c47f1b350b8e7118677118d0b762f185c50f9d0b563078508859715a40148566858306ec6c642bb8da61a84327425784ae0ea4160427d86862aba123c30d061209d211ec3310dfe0dd2115c33718dd08367258d4308f208341c6417f953a3df2046c2d305aa0794129405b811a016a045c08b0006037660b83431851022e04580dd000605fc123807704fa14ec115417f80ee1bea045c00301ba08f404583450479022e045817e847b022c37d40dd800608f415982bb0126000c11e82bb048e089c06e82cb023e082a165c34316e50aee03f823d00060a32000c4c5000201a2159c34314e108f6001823d16da29ac1598d47022e2b92159cb6d14d6047c608423d800608f2146c34304fb0d144e64247866e26aa11ec07f0df5082e1a18c1e825f0ed477140a5825e1df2046c66f05d6199a001c0a5000602340cbc33702b30d0c63c408d811a01dc00180c3014905464b880d71331031e06c8acc811b031c0468003124603760f08e4b06fe350c2cf88851d3a35da046c08d0125030e1a180dc811b) (q (ReplayFast.packedGroup 6 0x2962105c00117ad07460008a6a8363000454a41a5800222920cbcc4f128905ee0008c4f16c9059600081a48297000403f8dc081ef000413b40d38b9e2172054cbdd0151028e1a48b72811b00046d44065860a1a6a022c1731869002e0fa870a80030114005811f06c6028c014808d000201fc3784045814600041b1808d005201dc069400b80020d8c046807f0016028c014804502b20592022c045066e028c0008363011a01fc0058029005e24445a38c6c808b0d8c0518029011a2b640cb800180ca011408f8363014600a404681d100fe06c41d480f700020d0c5b440f780ca023403f81b1008a047c1a18ba8808b01940e88363011a01fc07b814b014600a40d883a902f6082c70a86d3020a109c1ac8819000a002c0ac804506620d0c54e8c05166e2d62105c363014600a4046807f036203dc00581590686328a0bdc363014600a4046807f01ee002c0ac8c2c8297028c1b1802903a206c41d480650296047c046807f16e200045b14155997200bc02282370661052e1b1808d03a201fc00580f7014600a40ac820a80cb052c2a1808d01460d8c014807f001603dc0ac80771972122c0aa8219043e06c42298343154a298c1ac8e1500ca1314368831b0d9205ea0d8c363011a01fc07b8077014600a400581590362011419882e5009e05141ca8275038a0d0c444421f811a01fc03b8de684330d8c046807f01ee01dc05180290016056410c41b186c6023407b8309014505ee6e9821e8297023403b814a82b30114172802f168e2b6207bc08d00fe2fe40d8811f066e336407b83371ea6023403f800b014600bc5a340f78362023403f8bf9023e0cdc66c808d00fe2fe421c80f70a8606c419b822102f60d64121810502b108861b1808d014600a44668dc4836306c411042238282116c206419786c6028c014819682b30d8c0518029011a0adc186414b83a20aca07bc33703a226aa051c0a301ee0cdc0a58afd011a028c0e8807702b2356c3b1802500d21a2433b8e231355056652b8a691512313c52e414b81460564051814b044508ae5de846f181d088e046807f0d262fe2051c08d014600bc0228d4702bf350c068c0d11d65028e051815f0456028c0af8337011a08f41118077150908f6046807f1ab9088e0468081181a2c3c3698e2f17e1057e19b815f01463d3a0d8c0770119057e19b80a302be363c046415f8146023411181b100ee057a0d8c08d00ee0234040807f1a8229a45458a8914ba2c3c36a86df0a6e0d6c0fc8eab1c1a127c0d84223814605e4046808100ee023403f8d4114d20aec587415f95fa295a07bc3371e9d028e046802f1d6607440af80f7011a028c11e8223195a2a845d18c2106b610e429b83690da638bc6034223847a057c0e880f7044609f45ba8bb708562c3c3698e2f16d509f608f8223844608f6046804506620e4c0af800b05ca083469e8de28447057c04680a302aa32e424181d101ee2acc539835b0a6e3ae458741d1810202320b6c0ff0939057e03f808c829711b46a1808c81ef052c26b808d06c6020403b80f7068e0a340af85a306d2022c240816d1846047c5bb416d811a02041b185a306d2135c04583fb16e2047c60e40f7811a02040a580f706b605b207bc08d010201dc0a581d104462dbc53684391c221b4c08b8ae7151e2fa407b8b32844714ac261808d1c42120c0408077008a0e3c70886d50dbe141c0fa8f5f0512290c0848a3083a30234040814b02db308c5bb808d010201dc08f8a7482bf0d8c2b1414b8296078404641558856057a0a5c14b02aa05b41ad8343195105b61ad811f024a32ec6fd415582960234051835b04f9052e0a58155085610e45b341558296150c6f086d30daa1a0c36f81551afa05b45b38adf020a2a3c597416d9afa047c0898b291579055604680a31972120c0228a611482299c261850703ea3d7c0848a2e829702340518cb90906052c0aa82ed085610e45d24155898a150c0aa8eab0df234ac7bf84dd07b6057e21c8a4a82ab29442198aa282971314032808d014632e42418543008a378470686d30daa11b43418d2b0d421b7c3f584dd1d56052c40c80f70ad600140fa83511ebe0f745ad414b94a22a8c0848a3f151e142c7af40a3808a0cc41c98cb919ca39cc2cf8e65071a356405b8b7b1cbd02361a2833702aa0234051888b111a3a640af89e51eee398c0a5415f868a05b419b808d01463a640e8814a814702341ac834515f2052c0af8155014605b4033820706c60d320afc08d06b20d1457c814b068a0d2c0b68067068a39246d18343130902360aa8337068a057c046841f085610e421b89e713ca2fe46bc89ee811b028c0b68337068a057c446888b011a150c40c82430046268c11e89670252044c71a89d282bf0d8c051820702da019c0aa815f02960ae4111834d82760f1430a8d711cd10ae61a2834b0856057e051816d011a0d1440c802302be05b415c814b014602346f086d31032006c395854304863a741a288a70222110c3b188bf13650ae60a580a3011a05b46f086d30d061a8440c801b0e56008c2a1824302aa0d14103836305721f6c221811313710ae674e804b00ce30bc17b81f5040215ac4b0899f1e4e394a0e8c113024a140c3ed4155857205b419b83450296055420f842b13ce27943f388f90196259c77387d682ab0ae41a680a3040e) (ReplayFast.packedGroup 6 0x361a099c07f0efa2bf416e82e302661a3609284b882671ee410d8f9700fe00e408983dd151e0264099833f05da0d3e0d78c2e85c701fc1a7824305c60d8a1a7cd6d0d1219dc1a4834e85bb1b3c34682dd0fe2068c03f82b900ce35b43448677067e0c2409380670076123403f87f5083e04c404c8e410e1230ba3fac58f1dee0d6216ec7fd0fee1ff43fa81a300f2183438a81a503a2130c29688010baa2dfc6d183bd18b6159c1bd82dc900304540d147fd8252068a346c68d0fe91fde03c86108feb01e4093468d83461fd403c860d043218442c681d11f161bac668868c8feb068c3fa812909191fd6033807f0252162c2c782b9044214b40dc8cd703ea0cfc1848e690fd7054c6fc46cf95fa01fc3be86cf0fd601e410c47f180f216323f6c0790bc51fae3f5807903a2313c0d847eb80f2174a367c1a30d9e1fac09482208fd7068c094858f189e160a367c1a302520d62022c0450339002600e8361077e1b3c034800916691536265854c8fd3042421b47818f02022a170c11f1895030606082e08f031f0c3c047d5823231ca3e8c60107ca2c7c0f547cf8a9e132c4028e83147102e667480b88a37153c265851b15e239e23e3cd091c721a9a3e1c5250a82022a3e0c0391a3632fa3dec00f01510fee19f811307f51eee092852a8f7301fc14647b780fe150a36dc6db0de63b923dac4c51aa50da61a4836887430d241d047b3972239c2216c5db085a1fda3d7c1bb1a691eb64ce80d915a11ea613982b28eab0dc43aa47a598a60d523d1cf010051189640286250aea09a4546477d8efa127a3d0c3cb06aa0e2453d47559bfa1d541c6479f8a7a2de23cec419113d016604c80391c4e09246f4847702e601640cf479b8b421e5629e838e8ad3108c21785688f170cfc1a84381870217bc4be478588de3c4a3abc0d701b624f22b7c4c506c515b619f834283431d5c2b64137826e035c4b9415783422f6c2b78e9d0706055a3c0c53907b51df61a486388ef3351c3594767989e0e523aec105022e2ada3adc75b06d61d7219ec899067a22323b1cd4706111d66084811f0ba91d5e19f834918f1195e08b86568ea73c941c48ac68e9f3a741908d930e970f841aa40a9864602a4192472d9cae0c82392c349067e2e2a1efc84b07bd1c8619f8bc88d670d242c1427386920e52077ce7b1bd209cc13080ee8a770d24527420d841a03da212c53b021e10921a7c6b306ad0a261448e23069d024627e80908007149468b800288330d2422e40c38a5a030a1fec30f083105660a483fc82a33d740ac40c7818e05422b7c57f0add000e103800280af0fcc02b457586a62f8a0d0c57503411a9e35380288e230224014470f999600a2386c7d50051153e2a780288e0b0e143ca46c59d7e2c8200ac579002915be2bb8ac08adb1b1450541a18ada15cc2b7838b056906760ce8b2303411bfe1a485b68df70d241ed46f18b6e0d242d546ef8b060d2415c42dd882e0b72376c9530dbb0cf44a546d787aa37c236acb1b09d9060619f8af6800b00140c046d38c1e034a368c6d106922002368c9ff067a2792366c3490361052e0a581b08d930cf44c746c7867e2bea362c33d13d51afe08c81a28d77036c06b852a8c770d7c31d46b39c460d32254c0d709511a566cd803b0dd20c8c23b836f07321a4e13784931bd50ab604d82ad13c117fe22485fe832f250c0cb8952817f02fc4a5834915111a3671185d28d070cfc1864377989e174a151c37705d9000600082a2824f0004093467180021f02337c001143519b60008a1c815f0004057466780023b2a331c0010f5d19860008d6e8cbb00044774657800221a232ac0011575193e0008ea28c930004752464580023a3a320c001111d18f60008c9c8c73000464c46358002247a319c0011121187600088c28c2b000448c41a38002068a308c001153118360008a968c170004481460980022e6a303c001116517f600089248bc700044a645df800229222eac001146d174e0008a5e8b97000454d45c580022c1a2e1c0011239170600088ca8b6f000464b45ab800227da2d3c00118c5168e0008c908b43000464f459b80022c222cbc0011831163e0008c108b1b0004548458b800232222c3c001122d160e0008c868ad700046464569800232122b3c001152515260008c948a8b00045ca4543800227ca29fc00115b914ee0008b048a6f0004585453380022c0a295c00112d1144e0008a208a1700045864507800222d2281c001158912e60008ae4896b0004649449f800227e2246c0011915121e0008ca0890300045b6445d80022d4222dc0011739110e0008b9288730004474443780022ae2219c001165910c60008b52885700045aa442780022c9a212c001169d107e0008b4c87f7000459f43dd80022cc21edc00118290ea600089f487430004647439580022e5a1c7c00119350da6000892086c700044db435b80022f9a1acc00117f50d460008bee869f00045fe434d80022ffa1a5c00118050d1e0008b64868b000460043438002319219bc00115e90c6e0008c60861b0004541430980023172176c00118150b9600089048577000463342b9800227c215bc00113f50ace0008990851b00044e3428980022f4a13ec001177d09de0008bd8848700044d2423d80022d7a11bc001177108860008bd0843f000456a42198002))) (q (q (ReplayFast.packedGroup 6 0x1e408d82b2860f0ae429581250bc50c0e15c83030bc601e454782b30212227a181c2b902262a3c44f42fb805200220ebc1d7083e040c29942df8eee18b43ba40c9873a03241cb8e4504be15cc2dc822d908a0ebc1d887748423173c427415b82b6084411680830b1d08b604082118572056c04489c8832311bc0dd855709b5056e0ad84fd010600220adc15b0a6227fa0adc2b902b601f44a7415b82b6269c6e186890cee330a0adc15b1402064434486f31ca233020c8c9ff137212bc66886eb1ca232020adc15b137207e410886ab0d42388c264415b8572056c16f82b905f6275c0f2817909ae13f41818305140a15642fb84fb101226e44ff822d03f21f843ec8191147612ac3cb42fb85720bf416fc08713250b766a48e7085b717d418b42cf88120bc46e742a18afe0f3c14a840f08150a561e78e0e851314d4756427d83760e520dec1bd0ede12dc39c41bd896612fc39a416d8c7206f410540319b263a4a005c07f093d0026004800b01021bba005c00900f600240428031041a002c071816d067e08861a180970b4d08362ef860d012e1842005c11f001202140db811f001505be04085ab012e127a005c04b0062021404086090e32130c01c82e1163605a43248a8f0346114c2a280ef082e0efc1b083471a76002c19a813d1db500c6018805381020592018c0850062014c2ef80b38236144a029c11f006202140db40318062021405985df0c2210bc02984530ace05bc07f820d1b7a0ff42e5866717aa1b4a106c72719d6015c1a9890f0b95002e73386e50e3a002a059c11f006202143248a8f0346114c2a281df01fe105c1068dbd072a0ff422d8bd501650836675872706a6015c487845a80a7012c0a08e8700a507867b1830c82db02047b18bde81c73d8c2f340a7823e0aca029ce9d040e089c39383de8063021404082e101190026004803100a601dc37740538886163432b858f0b1a1854246858703c2038c015816d0b16014c0d180590442029c6e140538a5a110c17e805282db038c0f0858f0c2a161c106816d0345083624685830a620104742816908860d642da869f1d91078622181338b1a043e082841e80a71a6c1ac4031801200c424081e1021e00e402983dd026601dc019828d067e0a24176413382661202029c109090100c6004805300ee00240188053041a046c08f8512841b140c03b816b824a177a029c03100a6043c0b586f1012600cc106811b0a6d0836296811b043e14ac0a7853e83af046c3f4416b80a6075c0874031806205ac03b820d023e1842106c0530062043c03b816b085e3d74020820d151e3a14229816904fa130c08f81a50ba6159c02c81f906c20efc0f7871d0e1509f608f860c841b01dc3ac416b80a600c47ae810f0c12170403b85df068e07e408984ed00b22a3c11e81ef0a8a114c1b08417077e1c74774403180a6043c0eb842f012600cc13e8a8f08a608342d5849f06c6090c2a184c303f205ac1b083bf0e161c7c0378030841b000c14a856d041a1c8214ac0390513012c1d38d3884fb0424218889f085610cc213827b8a5a053a106c14f0f15075e3048719056614b404983470066053c11e405380a612040eb81e1823612e20ebc0530902043c2f28133823e0742029c05303ae04cc03b820c826704cc029810f01d21aec04981e915fa19bc0e5872883af047c099c13300a606de092850280a7043c2f281b70c2206940d8805306ee08620dbc11f021e18242e081b700a608f41ca81d703c2179c31d834683af17044648d3d093906de2f28092835f14dc10f83370b8a18ec29f410f821e05be09081a2806301c4018410f821e04ce2ef80770f51043e32481a281e7045c25c4009801201fc37740a78d1219dc246835903f2193c12480a681c71de415c40098012037e06f807f0fd9037e03c86cc814f07e429686f31a9e19dc660820f0b6a11b4460400982660b7403f80df0f761a3413e81d702f20074153807f0292002407981af098614b46b68d530d1217842ec85db0de619dc66080a70f1607e459d869b1b9633540b782db1a4a11c436186bc814f35b434486f319821b7c6a784c3003a14b46a98067065630bc0fa8cd5041e084413d81b7014e141470e82df0c261c4c183400987f6038c144852d00ce01fc08780091cd207d466a85c480131094004853e8513044c21841d78d1a075c13ec1250a6d075e0a58131035e075c0fa81f90dca1e2a0ebcd6d0d12353c296820f0372049410f41af824a166a0a5c11301c7049421b40df80fe00e40a580df035e18cc32080e300fe39240d7c07f029609240d7833f0686165c31e803900ce0b3c73481f503ad038e0988de90132390414d80e31bad06be37d814b01be00e40d783c1026237a454780991c820a6c0718dd7087200242e141af82960924089801d086210cc261852d1ada07e434d8d530d120bec2eb86771b720b4a0a5c03900ce01fc0a58243051a127c3208e4902622a3c5bf8e4105361edc1de836103de0d8c48981f9063a1c6c0d78bde829700e4033807f029617f419f8343022610ac0988a8f1c820a6c1a741d78542335431c414b829609f46b686890cee0d6c0eb82950d6e044c1ee414b8072019c03f8d6d0d1219dc0a583c102622a3c720829b051200241a7878a8297044c218842709f21172099c2dd02663e5c0a542e39a36) (ReplayFast.packedGroup 6 0x132c2a789970c4a151c2938a3908aa0fd2058c54f199a15d422f899d0e22262c265887d10f62e241e489090c8e265c3128593130e072c2a38527037628e405840f582a213b4388898b0996153c4c484f30b8e056c4ce87c701ea18044cb898d062e151c14b82ff105103d62a784cb09e6171c0a8815b0f8e267427a84ed199a0f5c68a81e501e9056e0ad80e11281056e2a784cb09e617dc66685c702a22ce41cd84f50e22019c19381ea82a30acc6ff81511a7a132c2a7861f054a3714276899d01ea079c0f28a2d128103d64c387111316153c4cb81cb0376151c3bd80f50f4d055643e887b0b390546388898b199a153c43e887b0e1e17c4302899d132e072c4c381bb0a8e1e5a095c133132a0acc044898b06c20fcc27e812512ba265c7988531131e1214095410f856602244c5852d00fa25044ca84fd132e13e44c3810f0d2a12144c7414f81120aca099c2e1151e11aa087c36102550326159807d1282266c087836d0112262c09980c9132904ce099898f06be2bf44c38509131104ce710804b1bf2120c1ff840306aa01d4260898903ea38bc37c850481930acc044898b00fa25044cd810f0c560d84064898f1c42120c095c12b131103261f9832b07220324108410f856614d407fc089131503de71280a881a3012c01d80d11b3503ce01187b481d7014407440b3816612e2070c0e1006a0c8c03e8029001201e405b838701d61f5428140eb80fa00a400483870cc202da070c07d005200241e58c4111ee0384072ce9d1f1d038603e807702c902de01a8e8900fa068a059c21f0a7e053c29b40b18f9a1f2431687ca80bf056c50140438b8e1f92016c54f1b6500ae0758e4b0056010c0168f5d0606017c3d981170a0d017e0a48656805b0024021802b01d6020401681a30162017c08b85370b3614b429f869b060a142c2fc8b4b038d017e02180b10012017c620802b01d6392c01681a3022e141c29b85c50a7e364c62788b1043d02c60758081008600ac079405f8086019c0158306808703ac03b80eb1c96010c004802f0e2a069402f860d1b260f3c07b405f81d600bc02180090056135c7a081510619010e075807701d63d740158e4b0a260694021837f070a2d0c73881030ba9010e0a480b30b1900ae0758e4b008200b40d1802b1aaa010c03b8387034a163402f80590161017e02180eb0292017c01480771c960e1c2c6842f070602040f780b708a6159c0aa8d11061902de07580771c960e1c2c68a8f016304242ea405f80be392a021c0eb1c96010c02fc3870011010e0758e4b070e010c547811f021d010e0758e4b02920e0c1c38067008200ac6aa802d0346114c02f8397016204cc04c8e8501fe0bdc0728043016e0d940ba8da6816f09c479b404380823a1404c802b1aaa01d40218dd70af23532058c0eb1c9605241c3838308a6017c1cb838b008200ac6aa816f038a16f41d180e1016202dc0d68171023e18545a18ce104e905be0758e4b02920e1c229805f1c960e0c1cb8387008200ac6aa81c500e2010c66f811f0c29017e725838b070600a40158041010232e46fc8155065a0e6451981c5019a017c2de8075030a144428c84bd011503ae01380eb00f6178c6a381170a5503ae0758149012503ae075802d034600cc117816481d7009c01681a30c0203ac623816f006617940f4892f07de0a0416b83c9054905be013802d034618040758c47113e04142f140eb805a068c01380eb051a00a424f86330c8205bc1b183a9189e090c6c98e04833b167c373416f8b3e18cc32086e7004d03ae013802d034618040ef86410c6620441aa8d93188e351c322404589f60b6c3f7402d805a01140758243004e18cc3208e24808b03ac01682430076009c51486330c820a9c0ce807b02de2c7c6f7867308fa076c022419d805a03ac121819d188a0f020cec02d051a0bf424f80eb048600ec0138a290c6619042d5852d033a0ca4236847712120ef43558d2b09be175c2ee83e9056e11040e343bd851a127c76b8362833b00b40138387077900b60758e4b077e0f74016807707be0e1c0a8811d01ed057e0f8819c82a301040a8815e87bf2bf41ee42e59d3a0b921eec077023a0862075c0eb004e0efe03b83a681d70efc03b8e4b070e03aa1e7cdc51d6503ae04082a702f2392c26981eb023a0a9c0a4851303a208ec25482fd01d61f7a1e0c11d0bc50efe6a383bd854e1afc29543a7823a04842c6439d89ae1f0a1bbc53500c90b561b0853505a902ce32b80b286b717d470143598bf2311c7618146869f10d401480dd0b6e15041ed40dd8a8e14e406e430786061754081851286071f5c0828436858314f416041338eb204ca15ccf63066d029e2a280970969009e01382fb0b55009e1b182b909ae029c2958303060e178c03c807b05660a343e18121034600cc1218027066b090c1d4866f1b190c1e15c87bb014f0ae418180090052029c2f18307066a068c019822e866b029c2f182b900f2048415940a785720c0c004830707520cd405381311c910cd603380290b5618cc32086e51d6a07d40ff820102520a343e180930346355c37b82431bd23922183c3350bc60c1c04280a6860f150c1df80290b562f7c1ae831d06c631243758306866b2f7c2a1835d005216ac18e83bf06c63124375807b060f0a343e187c086070c0c18382b90a56)) (q (ReplayFast.packedGroup 6 0x11fc0f781348003033c000801702960f143f383550b9a188c1358e75001a012c5a48322819f005c11a80088003021c00b8009088e04ec6c480010cb634c2000c017010e0024042813b00f204bc2238d890dc2033c0f5800102aa0ed44504155810a04bc0678e31002e021c004807903d6111c1d588f9049904be09d8017010e002403c80cf0bf20c446fa8e77025e38da0a2ce2d0579033e04380cf028a0dbc09d84471dda00ec0a583c500f23b3c6c48a2911f20d5430b814f010a1cac2c480e508fe11a40af414f86de032c5a48267008e0cea0a5c0170011051609d8447002e00ec58f8009078a362419483550c2e3a6a07dc0890011033e223813b1b62005c0438008802f01e409d8087019e03ec00b80131af6052a09ac2cb0cde072c0a887970f36274207dc08701f60d542688ea100fe033c0ca80170096003401383231b4e049e30583410c6903ee1a980170092012c0428c31151a01bc29140cf8fce005c023804b1692398a00bc13b1de60be40678bdb002d033e0ca8087002e00e46aa8da300f203ec6d380cf064903ee0d2861d02261852067c0cf010e01fc013807908ee053a067c017007235540ca813b00f2021404380291de608040a2807f187a111c30c83cd1dda104437b8ddd03e203ec6d3832508c6117c06787dc81f70ad40e5866f0f1e1e441d68728802f021c03c814b032a021c0148ef3040204ec0a28079010a08a41e8870701f60274750800f002e027c66f8155024e04d40ad81ef0586390c23f819f051e0a4445082cb02de0d3c04d840104ad05be2b5850b024a172a0adc079010e051409d8ef30402065411483d101f602747508155024e0a9c66f809f002e1c1c03f80850052056c16c86031bfa15c42cc859104960b2c0e5866f0f2e1e243cc81510f1e1e4c256827882b73434142824504821ad41c6866f0e521e641d9878e82ab091c3578134829719743eb814b0a650546315834f05961e5a0a7c14f010a00a403f833f0546169c18682bb179235b400e854103721a24342868719ae1bcc33f86d903ea3bcc01e805501b20ec419b842d0ec5053e042813b00fe00a43728e211a52374c33781cb03de1e5c1a7814786920e3a095c12b15a20474515412b8232048c529411580a2036c3d64111996204441a48a088223020c2a4410f892a1482086c2b7005601fc22d40ff86a6145c14a841281f300ac03e87db127d03d6015807d01e7147c49f81031279023e038808701c2012c7108afd1d3a37e40798d4701ea06642ae8559011e0c841c2837f1b2603941cc8e71079210141f2825f11e201d41298e3b021a25ec4a4408f89c2023a07acdf91d3a3884025836d0d521d3c23c8473011e067427381aa81e701c474e8df901e60d5407a8089099a133c02f8e21010e03842bd8f690d261ffc12e8e97162e0c8423c85bd01fe03e411640ff928e04944b140f981f214c44c240f9802a047c4ab40f5899a133c0cc84e10ffe034e190836f01a503ce0388df91c42021c1a98373011e0c84192803901a70e645ee8692811f3a742398a3b0d26124c2bd86e504d2023c0a34071810e03842a784cb199a37b403880d31c422bf42478df90e1a0dcc07987a509e63c6419680390b5103ce6fc8373079239643548f7281a7034c3d18ccd09961c442a780e10f9e1c3c3e884f281a703843768071010e2602038c4cb0a9e01c4006804b009201bc28e8a8d0649026608f89fe80e31c442a780710a9a11f413281cd0d52225c0e58df9144501c65e3854f099637b466680d306521d5406983291aaa153c26584f30e1e0bdc66683d50e2203846d380991df601c2069c54f099613cc38782f70e220384007803b00e307ac38782c71cf203e403886a68193183c3d84015932e1b2415980b1002a266c03e80c912821564095836d0892264a064c073132a00544cd899d0c1e265c71082b30b661084064836b118a034a064c0151336267403989950c1e0324058c999002a266c0878073856600544cd807d128204ac4c98dc50112262c43e887b00e626646c98989163e265c627898680e70acc00a899b00fa250409589930112262c2968989119e25f41c385d701e6257200ac2b300fa25044cb80b1002a01cc4cc8989029e262c43e887b189a257401182c11c4a261a00ac14f131601cc4cc853d131202c4262887d10f6264c6c08129130e2634092895d1bd2389c74b8df319d211dc00a40b1856603fc039899901ea25044c480b1130e0094160899681eb01f415940b1856601f44a0898110fa21ec7124073856601f403980b1128203d4088898c816301cc265854f09e605540a880b1022903d6265854f01ea0a7c66685f703ee01c46b440738566132c2a780f5053e31445e3815b132613cc27a817502de07a428d8e79128234ec6b48073024a2c6c4ae417582ea33320b7c71100fa07aa07ac0f5199a05bc0bac3d307aa21f443d830082df153c26580f502b613d42798bc713261c44070894103d60b1c720845082b733341e983d50e22262c4c482b310fa21ec2368475130e265c03e87af128103d607a815185660544780899282a30f6408ac0e11302250207ac0f50b8e056a07ac15101ea02c44c9846d09da1c444c58ccd0a9e26241598e9f132e01f44a08115131a1ebc0f2898682b733340a880f501620f5c1b98995133a264c20d87111316) (ReplayFast.packedGroup 6 0x149429a836d0892284a04cc1350bc6003c0398045026a2544211814900e2017c439805d070e0dfc49e875701d202644a58df90732040c12f826f127e29e42f6409980be04d42f1807112ae01144a8832b072239143af844912b2173c307876480bf029409a805f127a01c402289531e621b7202fc07100be026408d8014814b01c4007805f023e02c404cc087004d0256038809500be017409d409580ba0a34007807300ba0e1c4b18135022e251a038c05d00e2032400a8095110e086c04c83870f661d7204cc0a50029025604a8387019201c404c88bd10ed026603880c9002a147c04a87b31d3a0cf204ac0c9002a01c404a80990a7a047c06b80b90d121bcc65f89b8817301c40648015023e2254449805d1afa01a46e1896b0036260478d89a71bd2389c23b80b881af032400a8071013202542378e51134d02e674b81730171032603880870c8218cc01380c91c4a0e1c3368243001e16ac1d482c106c5032602e80870519029602e811f13910256007811f1401023e2a08e0a80e304d405f813500ba251c007895512a614f42f1807112b2154c022895110e621d40258e211bf2021c54e8b1706de033400a807503ea14544a28355098a06444a1803b0602366c00c83d50316029449f4071826a003c4aa808f129e01744a3804512a20dec0be854100e1023e09a85e310e621d400787b3070e03d4039c087016101c62ed86da808b04d4000807300560114439808f129e10fc0388d5f00e20004039802b026a0114047894f087e32d44a9809512b23c4471f843b0b6603a43ab876880e304d402e8045128e255c4a281f900e20324296800100e600ac047894f1b8a1304439887501ae2a3c01b893f020e25241c0824912fa1184234819f0bae06d42ab84dc81af011409a80c901a21bb2067c1411ac5032609a805d008a251c0cb8956818314f44a9408f822201160008073023e01140008073011e065444a88930da234a43ff8f1c808b023c00080730056371426883c5087e01140cc850d019e102a04ac00100e63c04015408f800201cc28f808f000201cc015811f00be10fc2ff840d059e19ea047c00100e60474047800100e600ac6e284c11c8e149403889db13be13e44d080950dea1a2c0828d7d0fb62a3c4b2409580e2394426d408f80023c6c0394071801e0004039813512aa01c40258e21025e147a038c00f034101760078089005602140584045800201cc723802a801f01140078afd133d011657e800f008a005402e89a7026a047c4a1405d80ba011400a8089005501963f787d905ce349c76f405d8296011400a802b00e2017404a800f026a2bf44a189af00ca26b202ec045002a2bac0154045810e003c57e8242801f011409a800f128a01c44ab89530112313c0a54045808a003c038815b00bd0116007808f026a032400a8071008a255c4ef851f022e0b144b94045801e2bac0bc81090396052c00780c9002a023c022819900ba03040c284e109c604cc0aa89b31376220c3a981bb12c203a406b872882ab0b54627897d140d04ce5078c4f1381030600a84e5030901760228109029604d44ac80c109ca0172060c135011e25240848179018221d402281990396052c0648015026613843a9875701d21ca2099c13512b201766e2895105aa2512022c1090296003c038809502f2072c064813500ba011409980c1026a256436589528267023c084813302f2072c0a580c9002a1e5c0dd88990b620622099c17903960ac43cb4045802a13ec3008be100890426044800e8193021c007c08f026a009c2f18633005619040d180151a8e14ac3eb81311dce1b5c007809f1a41023e0648027011e351c091852a8193023c043811d0029023e09a85e300e2022409a895712a6021c00a82a702f2052c0e580c105fa14c4047895102660c5c084878c811f04d44a98957029614c406081cb010e0fcc047894b090a05542ac89590b9e0c5c06441558f2e1eac3e2847b092e34dc12e8269062504ce2ac81eb0f2d025604a8a0f0a622852084c00100e6235c02f811f022101761b6805d00e210fc02f8109022304d400080730236055449e410980e2017421f805f000204ca04ac5350a8e283202ec05d010e005202ec07102ea28540a58a0f0a620444211810902b205d409a89590296283c0388a15012a0524298845500ba13a40c2ce710a3d01766f284a3039624dc02e8185031a0cb412b409580e2283c6718f810b7e2a0412e8f69012905d6038814b010e005418281ab141a151c2d98175034906ae0a58087002a0c1403885350b9e05d41448a070b6606963a0883682eb29f44788cb7045a2c5c12b410983ca270462789ae8177171c352407180e200040398c510a3e01c4000807318a203e409a80bb0212253a0b7c97512e60ddc4b0415f84ae39141164155826a0424547893e82970a3410d8887029605546648141027627246ec8e1b1b1632d452d85fb1215056e043811f002905564bc814b02aa27241468087021200520aac28d0436221c6e2843f1bb236aa0a5c28d010e005409a89470a3e04ec4e4828d00e2273c04789c5010e005410d8887026a39c43d084cd1b26258c7358b1f03d6273424880e9090a035c3a2413b851a021c00a8135023e251a09ac079002a01f4015412f9992119c7af40cf878a3594467836f0ba100060438000802f)))) (q (q (ReplayFast.packedGroup 6 0x1682018c08101120214018807b000a0d242c181b1023e0e52018c0890796081c1138d4701ae018c2ad80e30182039401886bf0571018e03d80890102035c042806301960f2c0068207044e0014106833f05ca0884079830f0bf23d541ba80fd0dca1c9c7338d0116320a6c0fd8a87013a0a1c2af40f3823a068a071c3cb0bea0fba06bc0891a8e018c042800d01c61824281807b0bbe035c1a381f507960d54260804b1afa1a2433b8c7503a608f40b4803b07f2006206bc0850112038c03d85df1a8e00342e08207044e031c372813f0192035a031c3cb06aa134404280891a8e081c113855503fe2cf43d980c7001a023407980630ca903ce02586e505ee035e1ac8654811b0224040807b0119032e1038227019615540ff8b3d0796033e3d983ea81970f2c042800d040e022411380cb0b82038c025835507da0fac2fc85e90be60dfc2c484651dc22bb2065c089010a01ec1e58e6f1a8e0182064cb171bf10186106811700c1029e05385a2818f097c135813d11d903067b182e48173020400740b1867e31f2056c499095a1dca052c47d039501ce00080730b51027e041800481332b2c04ac341158501ce023805d04521ef47ac405d87a20d540a0840d082603fc22282f10f05011e1e8805d008e0504035835501fe032c7ac406b9c42012c097405d828201d40098f58808f00341e881411ace08a400080470f66392c02e8093006a311c7468e4300d501760a08eb100e9011e02e800107a2088c0a0807300ea1b940238d3e80e70f4402e835500ee119c710816480bb017400080718bbe06c402fc3490055017600083d1001a0504033809300a200ac2218ceb036d0036006805d008e012c000808907a200241118b491f09003604483d10282359c114805f00ea004c00681011b8a0c54192832308c23ddc6ec84d480bf02040008a8f01d20f440a08d67045207f410a821d00be376473583f7019e0e7c0a6405f80f6000454781ff00c208340fe8217042a08741e88355010200140a08d67045200046e783f7053a3d1402f40618a06166c04b853680bf036402f84d90e8e1ca42fc852902d9017e08b871880bb3d7c0ff80fa809b009c006804d064a2c5c554804589160cba013ce9d06620ccc354848b0e09006e237869d0f09005e3b584a10edd005619f8004801f0d24002c061002a001400b896b001e1a246be400f800a005400b896b0046003c4dc84c500ba272400d86f3004e269c193879f13fd009e02e80271391005e002800f00ba005c4b18961008a257c01282c112dd011600d8a16804f006c7268208802f0494002400f802a0014007841514010056022801700c200140138015020a256c02f805d12c614f44b74063988e17bc1bc809f1a163402022c00f002e351c4b84017800a009c0314005800a04d4030893d00e201cc4ac8045129e17fc00b4045826a018449e8027002a01144a8841d001e255402e8947000a006c074837d0eae03043ad4073826a018449e800f000a02544a7811b00e50256038813500c224f4007805d128e006c013801501e60c1462380e90eae025439e873f059202b439d4095949a0b340554071826a018449e80051292021c08c801480c3006c5ed405f9ce2130400d805f0dea1a2c348806880bf393426d4027810e001200bc135127e0014007810300e5001609a85e300be14ac011805d001e0a342d58045073a006c1b18005064e0cd2002c01b004e0174007802b0162001422681350bc6017c29588bb0c8218cc00b87d7013e3b9a02fc027001e00ac0588005089a01743208633003604d46ba80391176005c0b08d18800b003c2d5856f0036009c02e800f026a178c14685ab00c201141ce8543000a2f7c18e835d1b6d001600d8027001e36b4002849f026a178c3208633008a012c3eb852b07e21b8c6ba80391a0a05fc1db4005804e04d42f1801b00be36b444f8005021614aa002c05f008a150c1b0800f0b56130c013805d026a178c1468061073a1904319801b1aea1b8c2368db7048619bc002405f808a150c1b084fd004e017400781350bc60a342d5802b016201841ce801b089a1594086860f00be227c1e180710a5635d423686b90b9e1c8a038c05f113e04d408585e280bf01142a18027001e00ac058844d021a183c02e84fd0aca04d42f1828d0b560e7400d8d4707962df42958b1907de048c40582c70345006e022805d001e01c404a805f013202e4195801b005616ac2a1849f073a02c42618e4507220e1c29580230216227c5be8b19047e11342b28f390219006e038800f003602944de8a10814b006c02f838700e2130c4b980a50131006e02f83870132011400d896d014b021c031c1170029006e00d804501720cac02f8e45070e01c40078a11010e0e44052801501d2031c031401b80be0254038801b0a4a14b42a08e5d1429006e02280b90656017c722838700e2006c0438391002a03a409b806388461d841b5875e8037003c0398099012a017c1c3801b08da136c37586f519a21a2c6be84af12c1006e04c804501720cac722805d001e04d46cd8325003601a4340806301f203240f9842307221fec1b587f88193025404c805f070e01c42ff811702dd02e604c805f0172032400a8387022e259a064c0b9010e2f7a05cc05f06fe01c4022805d009637e41cc80cd0305029602f8095001e) (q (ReplayFast.packedGroup 6 0x11e41ab827f116e22e4484819d06aa1e1c794401d81ee009c00e847d005a020c002846d00860d5a00ec01d005a03dc08f8ca6803b020c002802708da35b425386850cfe03e41a4802d0106001400e802708da036c19f8c5500aa0d5c01e8ed100720c8c1c18d55004e11dc0168083000a036c74e8e211bf21ffc07d806b032a2d740898ca881f728cc54e832d030e062c39440f981060014013846d094e00b407a80f71626036c19f8c5515f601741ab40f78106003a07ac117005903ce6b68cd3011d0036006839c80cb003403240b3801a02ca078c00d02a1037600680dc81df00340e340e9801a1e02072c00d0f71038e00684ee81af003469b408b801a022a069c00d069d02be00680ae819f00345f040cb801a23c2064c00d11c9031e00689c28183003453c4093801a024a05fc00d059502e60068ae8816300342b140ad801a1202054c00d0409029e0068316814b00341ed40a3801a307a04ec00d03e1026600681ea812f00340f64095801a0bb2048c00d0391023600681ce811300340e54085801a074203dc00d14e101ce6fc802d0106001406d8149004e03a40548739063e01b61d7872e809b008435586ad0d2e3952021c0db18a900b60438083000a00b403e853a805b021c0168749001a009c3928e2108be3a74021805108fa029423c8e2d009a351c074834911a202344848f2b0e510136021802708fa38b4392804b08da0d241ab8ba118aa1a64046816902261b52016c06d0086013439284d7004e11b4710848b005a2aa41ab8bdb011a3152036c027007611dc02683490e4a0c8c46988d100ba1c140ab8c4b1741017601d8e9d1bf21cac07b404d804e11b402184a717660d040168b8e8087021c00680a2805b37e400e802708da14f4034868919aa1bcc0fa8c590dca13046c8402798620c84006808500e601ec21f83c51aca021c6a180e900fa009c0028043005a072c02e826704b206642bd8b611f120134252808c80bb00346ec81ef01221ca2016c38506fe10fc15083c51aca009c6a1803b005a053c33c805d1b6201b40a180a11df5010e006838506fe0a841e28d651b8a03a400281b5012e010c01d88ff0d8a053c6ec81f11d9e24ca021c00d000a38b410d8dd903de010c3a1833f04550216039807b087e0f146b28dc5004e1ba4710832106de15ec040c4650ba101ee006802701021ba4190807b1c0e29e43724081810e350c03e8005017e1c9419f8349022e2bea039cd4300fa01cc04280bf00fa01cc04280871a86001444480810112049404a408986822e1a042c02701a61ba2040c11f022e0602021c00d1c5a05146144027810e010c6cc8026809b1cc439c83a50e6500b61328088804f1cb4016804d0b8e010c042804b0642009c38687e280f70324190402d801a010c042802d009a38841908df906da143c58b88f100f5018617382eb00c223d2026c043010a350c19283210072391407483a2805b003401680851a8600140408da101d204546cd8321009a072c0de80b0810333946a1800f0101010e6728042812f003421481bf0119010e1908c310085024606d80d90131010e02180910996154c042800d089e350c2248d9b03de072c1dc88891bca1994168865f05b102460218449089e0d541b8832500720e342ca83250072366c2a98d43001a072c6f28888811b036c06c8aca802f005c3b8877509361db200bc0ad002d010e1b58321008615dc2c0857d0e0a30c40784043812e02146a1808708aa00340218e5701221404118823304b2098c18c8a3904ca073c47f808c81230034130861b12760242044c00d0111025e0428ccd07c2021c22a408599ca0212044c259039e3afa042c08518620222048c5af0b5a129404d8938811b00343f281ef05a60ab2044c43f00e50216672832506420db401c81991abe01ca040cab1176a047c655407b85e601ec32186370ca2210203dc07b0c7e192c438407b907a18c441f40638c5e0b7a006c0850112003405c8394801b0234082800d011202043ce406189a2043a029c25f18fd00c631485cd1b8d0036042803100f602240068d4700a619542ef40538d7e068c08e85128063022400681a300f619241d385de801b01ec006808900a60782006c00d011200a402980310102001403d85cb0362183429c806303b20182031c5d30052183400d821880c30034044805300f600c404281ff00963d7c10382271d3a031c17b8e7b007606cc0e085130bda0c2c1208e7f0aa20b642cc8f7d171a177c74e811b01221632006c07b001a0504044808500a600c410684591e5e0022006c0610112021402980310e4e01ec2e5820d001a159c22c805680c3014c04481dd03c1014e042808900a601840ff80890052012c7af809700c6081c11381ff1d3a031c0258f5f010203bc1dd8b1a80c702240188457010203a403181b70885025e03083cb03fe012c7af8e9d011200c410382270123116406740638062022403181170a15018e04080890d7610ec03181170b89018e08b859b0a721d32030c06700620224006809d026203042b08063014e025c22c8421012218e430485b300c22f5442a40c18112027409880fb001a00c4334409d81f6340404e8013006200341e580fd1a12019c0448075010a087422c84071e5e018c053809708420fd204bcc830c7a14bc2db40638062022422d8487012e) (ReplayFast.packedGroup 6 0x42013c5cf004d00467a880350336031411c8251002205c405480bd1a3209b43624035834e0222012c049008237343608283011100862fa870f09ea173c019801301c213346d785fb00ea00d401081a313c2276404f822507ce00dc12880eb004a037406781a909462e0201bcb1d006e1224759808914461efa010c2ab0042027c1288b1d09123da404484a50f7d00d6130890100a5008601c80208027021c00a81a300260aac128825d050603447b486c1094a0a4c1c740338bf600cc043801503460954155801399fa2d5c7738013175500ce2fa870f0b9e00cc11285f513c236bc27a83eb006a0aac118824f1eae09841c440358bea278467e82dd1f3204aa019c5f5001e1162013c027013e1162013c225013e0432012c0c7051202ac57940218056034c00cc12300b9005e0d1801b05fe184407182890acd001e003800f003201e41394007801e001c37f802a800f005c003800f029202e40108025004e011c015801b002a38b4017809508821dfc04b80eb0e51009e015862b0036022c0cc8e2d005e04640d18027006600ac0a4801501d6114c2b4873280673d541b487b2804f00ac0818418804b003c01081190065008602f8072802f003c01580db001e00ac0138017004a0d3200bc00f004e0d34007801b004e0d14296887f08720084003862b029200ac00a80ef016203ac00487370e8e28a46e28441031e29dc6ca8081002d009e010800f0056006c01a802700be18e201ac02b004a18e400d852d006a0c94236803f0d563b24019c033034500fe37e801a804f07e4296820f0d561ab4350867f0d62343a010c00f003600841a2852d0292009c0158015005e02c40734021801e00ac0138051004200d400d827b007e19f434b82e2807f00ac02a803f014a0d0a028c02b003608dc105804f0a5a07e400f820f0d561ab4350867f0cb2343a013c02b1c5a006a003c00f006a00ac00d806701aa014405c80611c5a00ac00d85410166007c04786ab0d5a1a8433f8055000e0c942368027046e16d4105406180a2003c00d80d50a82019c01580bf1c5a00bc39b87ab019201841748eb480a303540078067017202fc02840b981b600aa028c01b0a8200ac0a480150172078c3f7874701960a2c02840b9803615040a4802b002a03ac05c40d5801e019c1a584c500560354012838e81ab00d400d80d504261aac6958d1c81ab1e5400d40678056006c0a48015060a02bc03380d5006609dc0dc80bf071e00bc29e80e781d61cda072c4671c11038e000800f01a6000401c40dd8f0e13ac0cd40d38056177a068c25d04b602a2028c05101cd023602880ec81130144046402f80a20222002c02f000901fe03f80048083010400240c39c46030a013c1b9004d02ce00a80b2819b00540d740bb819a04b2030c26900c1018e2eb80628173052407140ad99aa006a052c0e1045d028e09c8e28813b00543314095802a075a001c0030035024e00a8670810b2ad438b4083802a1952006c00d003501f600087b680f718ac0694077802a19b2039c0150b8901c600a853680db0054299406b802a144a033c0150a15017600a850280b3005419b404f802a087a026c0150c0d00960df801a803b00ac38c401b801e006c05680a50692039200dc00f00560d240524015802a006c00e80510056009200ec015003a024a021c02b00730144049402d8a4a03a42db852501ba022a00ac03900861cac00e8d47001200b4000801505ca38846fc8d29009e0cb40a98a9d02ee080c28885191cc2022c04e862b089619d2021c07f02c9006e00e80430002005418687eb003a02140d8804300fe00140df802d0c1a14f46a3858d03ea174c10784c500361aac10c8d2b0d4216146818a4703aa068c2eb81c30b95010e00e8070805b351c17d401d9a8e0bec00a8077003a00cc016822f012900b603b801d00660054016822f0b4d00b603b801d00660054016822f063500b603b801d00660054016822f06a100b603b801d0066001429e8015003608bc5e4401d834601e40028273000a04843594015802a007419f802a802b01fc00a401d802a00742ef8025872a392c1c38009119217042218025047a04a40d1805905c100960148719015a00941608346803b0cfc00cc0770009003e0418019003a01f4007807a804f0134109401981ee01f40418005008638b4044801d005a009c45488ab00ce2a247108df908be00641c98a55017633d43818aa9196a1ffc03940199bf2388402580db06ae00844548e2d08da2a7402e8a631a76236c00c8aaf0072153c2a68a27020628f202ec45f05321c0c5548a3300da1ce2021c083000a0d2403e804300ba009c23b802d003a052445488ab153e048453f8e270e01019e041801480bb351c021c07d00ba020c0028339003b028c6a38043004e0074041800500d638b423e80a3037e00b4033814908da24ac65384a719520cfc63581570e0101ae07b806b0147020c0028349014601740168083000a045c36340a3810600141a48083000a007471680f501710076016801d014603dc08b80b880bb017406840a381ee0074035c0431a8e028a021c11f0059007600e8d47004e020c002802d003a03dc021846d00d60d5c07a8b11116e22e42538e25162501ae0138083000a00b400e80f7008611b413f8b11094e03cc5898f011629010e236847d08e6))) (q (q (ReplayFast.packedGroup 5 0xe5457e817b04790046007801100fe034a008c349001e06c2005c00f0016004c00880130032396c0054013802600a400582a7016e000400b8e5b0041005e0058601002e0fbc7948c4707920f1c27987d708f211cc04e40178052000400b800b0c02396c00d80251c5613cc15f831f16fa3acc3eb80cc804b0d4c21e40218036172c2b386110ba60b5410c4017804a002c009802900360a9c05b8601002e3ca42d284f303ca2a04236809b00420432012c001002600a42e740178016004c3008e570136005a010c5cb090e0d2c13b8e2d00ee236a009c02900161804009802100020abc6fa889d089a33741e4866b014618a2010c025004e002c15380b70bbe017401183471cb6008411e40278022002a012c00b054e02dc021800b102a006600c823c804300a4304801b03f2131c56486a3032611b413e8d868027002c18880130032396c11e4019805218241a387670035004e005831100230a9c05b80428017002c0a4800f01c2010a005c00f0016004400080208023068c07080190bbd002e00781a301c2002c0d8812300e5002e00a80e100162bf406b847308f230dc0d1802900220fcc013802f0026113454084b1004a15ec0ce402f95fa03840058027005e01040028d550646364c04c84f6804f098413880910c990096014801b089a005c03d82ff0066009411d804d004d009640f881d1046209401281630766018a019c68f004f24241f74025903a189c413401380360e5402e8609047a14c40dd875080230db402b80e100520fcc00580170976004c00884f301ae02146c9401187e600a4009801508e600441e488ea80230e1425d80110cf1004e25d83e91d220d6c1e48479002309642de805a8017002c2fa80110026029c000801700ae00861d0807c80270044014800b0bea17ac0d18e3f002e006c17f807b044a20bc41b8621087616cc000839480230db4005c5f507c6004c00589e1002e021c1aa8787014e13ac0088f150b7636741554017828e0432005c01307c617d4005808706aa1e1c05384eb1c7e0042005c00b0bd617d41f18ccd002618841f385fb002a03840d18b1f04aa026400b80b500f6194a00bc01b03460bfc00b87f30fa61fbc27f812300e1004e000843f01c2020c071400b83ea004c1f18ccd0bea002c04383550f0e029c27580d11b2e0042005c5fb0bea0bd41f183e7034611640708b1f199a01ec010800500fa002c194860f09e2202a010c07b1c7e006c0178e2d01e2152c3e48e4302ba199c07e809280270f8c66685f5000210fc6e280af00f613ac0324011806600942fa870f0b9e13d42fd85eb0026009c008802105de01d2008c0d10182) (ReplayFast.packedGroup 4 0x5aa002c0050071002600180088017000c17d400581c2001a001c00f0006001401c800b000d000e0008005001e00540098017003200341bf80d101820e6404680e50016000c0588f8902bd003650b800c8033003450b874b06fe0064002800f002e0da40098015001a00ec06880c1011a39c405085c910ca04e40b3401980de004a00bc00f001a001400c804b024e005a00cc00d0076003c0028d55002f0da47124013801a28a401d801300963a7439580191c32005c02287051025005e00986e5027200340258a29001e000400580b101de00c41548292802701e4007800d000a006c000812706d238940078367000a1a0c19f8005001e002c2d383431ada1a2437986df0cee0d240618350801b003c0008013001a01e4002801b002e01ac02781b919ae07d419f8059009600646fc4017800a006c716800f00f2001400b86cc8033000403a8e190175005e00280d9003e003c0008013001a006c6b686890d0a353c33f820f00aa07d401e8bab0fad004e005800f0dfe001603f800b000e003c01580d300ba008c034800f00560e5434486f30016003c00e802b068e1314002801b1a363162005c00f001500461a480728017004c070803901c20044005800f017e17d42268e6d002e1f5c03940178692004e03f809f0056006c005854f0c12)) (q (ReplayFast.packedGroup 1 0xa4016800b0b0600340088309068201fa008c6e503ea02b403f400d800601b4098810b083d002e003807f024a0042003c003001e110c02e800b000e) (ReplayFast.packedGroup 0 0x20524007800500550006007800701be000c00380010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24522 : (runProg 6 (evenMask 217) (s24522,get4 s24522 0) p24522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h71 h72 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5493 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1193 71),Z6871,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2414,(R Z7610 u85 85),Z2414,Z2414⟩,Z3204⟩,⟨⟨(R u72 (R u71 Z385 71) 72),(R Z5978 u85 85),(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨(R u91 Z1421 91),Z6990,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2589 u116 116),Z7795,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3372⟩,⟨⟨(R Z670 u69 69),Z6526,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1622,Z7264,Z1622,Z1622⟩,Z2824,Z3830⟩,⟨⟨(R Z906 u22 22),Z6773,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2150,(R Z7440 u116 116),Z2150,Z2150⟩,(R u121 Z2941 121),Z5247⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5634,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1240,Z6909,Z1240,Z1240⟩,⟨(R u44 Z2441 44),Z7675,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3258⟩,⟨⟨Z455,Z6066,Z455,Z455⟩,⟨(R Z1495 u85 85),Z7024,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2652,Z7817,Z2652,Z2652⟩,Z3519⟩,⟨⟨(R u14 Z687 14),(R Z6616 u116 116),(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z7303 u116 116),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R Z2857 u103 103),Z4659⟩,⟨⟨Z934,Z6795,Z934,Z934⟩,⟨(R u44 Z2226 44),(R Z7475 u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2981 121),Z5348⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1344,(R Z6933 u85 85),Z1344,Z1344⟩,⟨Z2464,Z7707,Z2464,Z2464⟩,Z3275⟩,⟨⟨Z509,Z6262,Z509,Z509⟩,⟨Z1530,Z7191,Z1530,Z1530⟩,Z2700,Z3602⟩,⟨⟨(R u71 Z765 71),Z6716,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u36 Z1828 36),Z7364,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2874,(R Z4959 u22 22)⟩,⟨⟨Z1016,(R Z6817 u85 85),Z1016,Z1016⟩,⟨(R u37 Z2285 37),Z7506,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57),Z5404⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5853,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),(R Z6965 u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2519 121),(R Z7772 u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3303⟩,⟨⟨Z593,(R Z6402 u85 85),Z593,Z593⟩,⟨(R u27 Z1565 27),(R (R Z7223 u85 85) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2780,Z3763⟩,⟨⟨(R u72 Z821 72),(R Z6751 u85 85),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u37 Z1972 37),(R Z7407 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2906 u116 116),Z5032⟩,⟨⟨Z1137,Z6838,Z1137,Z1137⟩,⟨Z2356,(R Z7562 u116 116),Z2356,Z2356⟩,Z3175,(R Z5439 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5504 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1208,Z6877,Z1208,Z1208⟩,⟨Z2427,(R Z7639 u116 116),Z2427,Z2427⟩,Z3209⟩,⟨⟨(R u72 (R u71 Z389 71) 72),Z5986,(R u72 (R u71 Z389 71) 72),(R u72 (R u71 Z389 71) 72)⟩,⟨(R u91 Z1425 91),(R Z7005 u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2619,Z7805,Z2619,Z2619⟩,Z3378⟩,⟨⟨(R u14 Z675 14),Z6582,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1635,Z7269,Z1635,Z1635⟩,Z2830,Z3866⟩,⟨⟨Z914,(R Z6780 u85 85),Z914,Z914⟩,⟨Z2162,Z7456,Z2162,Z2162⟩,(R u121 Z2945 121),(R Z5314 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5659,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1246 72),Z6915,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2445,(R Z7682 u116 116),Z2445,Z2445⟩,Z3263⟩,⟨⟨(R u14 Z471 14),(R Z6086 u116 116),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1501,Z7029,Z1501,Z1501⟩,⟨Z2656,(R Z7838 u116 116),Z2656,Z2656⟩,Z3545⟩,⟨⟨(R u14 Z691 14),Z6626,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7316 u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2861,(R Z4937 u22 22)⟩,⟨⟨(R u91 Z971 91),(R Z6802 u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z7479 u116 116),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u57 (R u27 Z3014 27) 57),Z5366⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5819,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1350,Z6938,Z1350,Z1350⟩,⟨Z2475,Z7718,Z2475,Z2475⟩,Z3279⟩,⟨⟨(R u91 Z548 91),Z6318,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,Z7197,Z1539,Z1539⟩,(R u37 Z2720 37),Z3661⟩,⟨⟨Z777,Z6720,Z777,Z777⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7368,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2878,(R Z4963 u22 22)⟩,⟨⟨(R Z1037 u116 116),Z6823,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z2310 101),Z7531,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121),Z5412⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z5863,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),Z6973,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2532 121),Z7782,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3312⟩,⟨⟨(R Z613 u108 108),(R Z6420 u85 85),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1585 91),(R Z7234 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2786,Z3789⟩,⟨⟨Z830,Z6756,Z830,Z830⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7419 u85 85) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z2911 u116 116),Z5039⟩,⟨⟨Z1141,(R Z6852 u116 116),Z1141,Z1141⟩,⟨(R Z2376 u102 102),(R Z7572 u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3187,(R Z5450 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6881,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2433 u103 103),Z7661,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3221⟩,⟨⟨(R u72 Z396 72),Z6000,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z1429 91),Z7010,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2641 u116 116),Z7809,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3470⟩,⟨⟨(R u14 Z679 14),Z6592,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1648,(R Z7287 u116 116),Z1648,Z1648⟩,Z2839,Z3880⟩,⟨⟨Z924,Z6785,Z924,Z924⟩,⟨(R u44 Z2175 44),Z7460,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2973 121),(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6920,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2449,Z7697,Z2449,Z2449⟩,Z3267⟩,⟨⟨Z489,Z6198,Z489,Z489⟩,⟨Z1507,(R Z7033 u116 116),Z1507,Z1507⟩,⟨Z2660,(R Z7845 u116 116),Z2660,Z2660⟩,Z3551⟩,⟨⟨(R u71 Z752 71),(R Z6693 u116 116),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z7335,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z2866,Z4944⟩,⟨⟨(R u91 Z980 91),(R Z6806 u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7483 u116 116),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 (R u91 Z3041 91) 121),Z5372⟩⟩,⟨⟨⟨Z141,Z5839,Z141,Z141⟩,⟨Z1356,Z6944,Z1356,Z1356⟩,⟨(R Z2482 u108 108),Z7724,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3283⟩,⟨⟨Z560,(R Z6334 u116 116),Z560,Z560⟩,⟨Z1548,Z7201,Z1548,Z1548⟩,(R u101 Z2738 101),Z3689⟩,⟨⟨Z783,Z6726,Z783,Z783⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7373 u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2889,Z4991⟩,⟨⟨(R Z1041 u116 116),Z6828,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z2317 101),Z7540,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3144 121),Z5417⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5872,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u91 Z1391 91),(R Z6978 u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2565 u34 34),(R Z7787 u116 116),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3319⟩,⟨⟨(R Z617 u108 108),Z6462,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1592 91),(R Z7244 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2797,Z3814⟩,⟨⟨(R u65 Z859 65),Z6761,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u121 Z2096 121),Z7429,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2932 121),Z5047⟩,⟨⟨(R Z1145 u85 85),Z6857,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7599 u85 85),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3195,(R Z5462 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5599,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u72 Z1235 72),Z6902,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2437,Z7665,Z2437,Z2437⟩,Z3245⟩,⟨⟨(R u65 Z437 65),(R Z6016 u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z7014,Z1470,Z1470⟩,⟨Z2648,(R Z7813 u116 116),Z2648,Z2648⟩,Z3491⟩,⟨⟨(R u14 Z683 14),Z6608,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1657,Z7298,Z1657,Z1657⟩,Z2850,Z4059⟩,⟨⟨Z930,Z6790,Z930,Z930⟩,⟨(R Z2219 u108 108),Z7465,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2977 121),(R Z5324 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5748,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1307,Z6926,Z1307,Z1307⟩,⟨(R u44 Z2453 44),Z7702,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3271⟩,⟨⟨Z501,(R Z6220 u116 116),Z501,Z501⟩,⟨(R u14 Z1516 14),Z7180,(R u14 Z1516 14),(R u14 Z1516 14)⟩,(R u36 Z2664 36),Z3577⟩,⟨⟨(R u71 Z758 71),(R Z6700 u116 116),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u36 Z1824 36),Z7347,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2870,Z4949⟩,⟨⟨Z1001,(R Z6812 u85 85),Z1001,Z1001⟩,⟨(R u44 Z2242 44),(R Z7493 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3100 u116 116),Z5400⟩⟩,⟨⟨⟨Z175,Z5849,Z175,Z175⟩,⟨(R u91 Z1378 91),Z6951,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2486 u108 108),(R Z7729 u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3292⟩,⟨⟨(R u44 Z580 44),Z6370,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1552 u78 78),(R Z7211 u116 116),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2764,Z3746⟩,⟨⟨(R u72 Z811 72),Z6730,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u37 Z1960 37),(R Z7384 u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2899,Z5008⟩,⟨⟨Z1132,Z6834,Z1132,Z1132⟩,⟨Z2329,Z7545,Z2329,Z2329⟩,Z3166,(R Z5427 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z381 71) 72),Z5966,(R u72 (R u71 Z381 71) 72),(R u72 (R u71 Z381 71) 72)⟩,⟨(R u27 Z1398 27),Z6984,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u98 Z2584 98),(R Z7791 u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3327⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z6500,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1603,Z7260,Z1603,Z1603⟩,(R Z2804 u102 102),Z3820⟩,⟨⟨Z883,Z6767,Z883,Z883⟩,⟨(R Z2112 u97 97),Z7435,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2936 121),Z5053⟩,⟨⟨Z1152,Z6861,Z1152,Z1152⟩,⟨Z2404,(R Z7603 u85 85),Z2404,Z2404⟩,Z3200,(R Z5481 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5495 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1194 71),Z6872,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2415,(R Z7611 u85 85),Z2415,Z2415⟩,Z3205⟩,⟨⟨(R u72 (R u71 Z386 71) 72),(R Z5980 u85 85),(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨(R u91 Z1422 91),Z7001,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2594,Z7796,Z2594,Z2594⟩,Z3373⟩,⟨⟨(R u14 Z672 14),Z6570,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1623,Z7266,Z1623,Z1623⟩,Z2827,Z3854⟩,⟨⟨(R Z909 u22 22),Z6774,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u98 Z2152 98),Z7442,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2942 121),Z5264⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u72 Z1241 72),Z6911,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2442 44),Z7676,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3259⟩,⟨⟨Z459,Z6070,Z459,Z459⟩,⟨(R Z1498 u85 85),Z7025,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u36 Z2653 36),(R Z7833 u116 116),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3521⟩,⟨⟨(R u14 Z688 14),Z6618,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z7305,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R Z2858 u103 103),Z4719⟩,⟨⟨Z935,Z6797,Z935,Z935⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7476,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2982 121),Z5352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5798,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1345,Z6934,Z1345,Z1345⟩,⟨Z2465,(R Z7708 u116 116),Z2465,Z2465⟩,Z3276⟩,⟨⟨(R Z510 u78 78),Z6264,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1531,Z7193,Z1531,Z1531⟩,(R u37 Z2703 37),Z3613⟩,⟨⟨(R u71 Z768 71),Z6717,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7365,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2875,(R Z4960 u22 22)⟩,⟨⟨Z1026,Z6818,Z1026,Z1026⟩,⟨(R u37 Z2291 37),(R Z7508 u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3118 57),Z5405⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5854,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1383 91),(R (R Z6967 u85 85) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2523 121),Z7773,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3306⟩,⟨⟨Z603,(R Z6406 u85 85),Z603,Z603⟩,⟨(R u27 Z1572 27),(R Z7224 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2781,Z3776⟩,⟨⟨Z822,Z6752,Z822,Z822⟩,⟨Z2011,(R Z7411 u85 85),Z2011,Z2011⟩,(R Z2908 u116 116),Z5033⟩,⟨⟨Z1138,Z6848,Z1138,Z1138⟩,⟨Z2358,(R Z7563 u116 116),Z2358,Z2358⟩,Z3178,(R Z5441 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5505 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,(R Z6878 u116 116),Z1210,Z1210⟩,⟨(R Z2429 u103 103),Z7652,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3211⟩,⟨⟨(R u72 Z390 72),Z5994,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1426 91),Z7006,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2632,Z7806,Z2632,Z2632⟩,Z3380⟩,⟨⟨(R u14 Z676 14),(R Z6586 u116 116),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1643,Z7270,Z1643,Z1643⟩,Z2831,Z3868⟩,⟨⟨Z916,Z6781,Z916,Z916⟩,⟨(R u98 Z2163 98),(R Z7457 u116 116),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u57 Z2950 57),(R Z5315 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1247 72),Z6916,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2446 44),(R Z7683 u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3264⟩,⟨⟨(R u14 Z472 14),(R Z6088 u116 116),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1503 14),Z7030,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u36 Z2657 36),(R Z7839 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3546⟩,⟨⟨(R u14 Z694 14),(R Z6658 u116 116),(R u14 Z694 14),(R u14 Z694 14)⟩,⟨Z1765,(R Z7323 u85 85),Z1765,Z1765⟩,Z2862,Z4939⟩,⟨⟨(R u91 Z973 91),Z6803,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2235 44),Z7480,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3029 91) 121),Z5369⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1351,Z6940,Z1351,Z1351⟩,⟨Z2476,(R Z7719 u116 116),Z2476,Z2476⟩,Z3280⟩,⟨⟨(R u91 Z554 91),Z6320,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,(R Z7198 u116 116),Z1541,Z1541⟩,(R u101 Z2729 101),Z3663⟩,⟨⟨(R u14 Z778 14),Z6722,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u37 Z1880 37),Z7369,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2879,(R Z4964 u22 22)⟩,⟨⟨(R Z1038 u116 116),Z6824,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z2311 101),Z7533,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121),Z5413⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z5869,(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u91 Z1388 91),Z6974,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2537 u97 97),(R Z7783 u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3314⟩,⟨⟨(R Z614 u108 108),(R (R Z6434 u85 85) u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1586 91),Z7239,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2788,Z3810⟩,⟨⟨(R u1 Z836 1),Z6758,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u72 Z2057 72),(R Z7420 u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 Z2915 57),Z5042⟩,⟨⟨(R Z1142 u85 85),Z6853,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z7579 u85 85),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,Z3192,(R Z5452 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6882,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2434 u103 103),Z7662,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3233⟩,⟨⟨(R u72 Z405 72),Z6006,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u91 Z1430 91),Z7011,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2642 u116 116),Z7810,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3473⟩,⟨⟨(R u14 Z680 14),Z6594,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1653,(R Z7288 u116 116),Z1653,Z1653⟩,Z2841,Z3881⟩,⟨⟨Z925,Z6787,Z925,Z925⟩,⟨Z2207,Z7462,Z2207,Z2207⟩,(R u121 Z2974 121),(R Z5321 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6921,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2450,Z7699,Z2450,Z2450⟩,Z3268⟩,⟨⟨Z495,Z6202,Z495,Z495⟩,⟨(R u14 Z1510 14),Z7034,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u36 Z2661 36),Z3563⟩,⟨⟨Z753,(R Z6694 u116 116),Z753,Z753⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z7337,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2867,Z4945⟩,⟨⟨Z985,(R Z6807 u85 85),Z985,Z985⟩,⟨(R u44 Z2239 44),(R Z7484 u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u44 Z3069 44),Z5386⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5843,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1357,Z6945,Z1357,Z1357⟩,⟨(R Z2483 u108 108),Z7726,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3284⟩,⟨⟨Z565,(R Z6336 u116 116),Z565,Z565⟩,⟨(R Z1549 u78 78),Z7206,(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R u101 Z2740 101),Z3690⟩,⟨⟨(R u14 Z789 14),(R Z6727 u116 116),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u101 Z1901 101),Z7374,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2893,Z4998⟩,⟨⟨(R Z1065 u22 22),Z6830,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z2320 101),Z7541,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3149 121),(R Z5420 u22 22)⟩⟩,⟨⟨⟨(R u71 Z343 71),Z5954,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1392 91),Z6979,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2573 98),Z7788,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3321⟩,⟨⟨Z618,(R Z6478 u116 116),Z618,Z618⟩,⟨(R u91 Z1596 91),Z7246,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2800 u102 102),Z3816⟩,⟨⟨(R u65 Z866 65),Z6762,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u121 Z2102 121),(R Z7430 u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2933 121),Z5048⟩,⟨⟨Z1147,Z6858,Z1147,Z1147⟩,⟨Z2382,(R Z7600 u85 85),Z2382,Z2382⟩,Z3196,(R Z5463 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5601,Z35,Z35⟩,⟨Z1236,Z6905,Z1236,Z1236⟩,⟨Z2438,Z7666,Z2438,Z2438⟩,Z3246⟩,⟨⟨(R u65 Z441 65),Z6018,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1476,Z7015,Z1476,Z1476⟩,⟨Z2649,(R Z7814 u116 116),Z2649,Z2649⟩,Z3495⟩,⟨⟨(R u14 Z684 14),Z6610,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1658,Z7299,Z1658,Z1658⟩,(R Z2853 u103 103),(R Z4315 u22 22)⟩,⟨⟨Z931,Z6791,Z931,Z931⟩,⟨(R Z2220 u108 108),Z7466,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2978 121),(R Z5326 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5749,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1324,Z6927,Z1324,Z1324⟩,⟨(R u44 Z2454 44),Z7703,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3272⟩,⟨⟨(R Z506 u78 78),Z6226,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u14 Z1519 14),Z7182,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2665,Z3589⟩,⟨⟨(R u71 Z759 71),Z6710,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u36 Z1825 36),Z7348,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2871,(R Z4953 u22 22)⟩,⟨⟨Z1002,(R (R Z6814 u85 85) u116 116),Z1002,Z1002⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7497 u85 85) u116 116),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R Z3101 u108 108),Z5401⟩⟩,⟨⟨⟨Z181,Z5850,Z181,Z181⟩,⟨(R u91 Z1379 91),(R Z6955 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2487 u108 108),Z7730,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3294⟩,⟨⟨(R u44 Z583 44),(R Z6386 u116 116),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1554 27),(R Z7218 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2776 u22 22) u38 38),Z3747⟩,⟨⟨(R u72 Z812 72),Z6748,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 Z1961 37),Z7386,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2900,Z5022⟩,⟨⟨Z1134,(R Z6835 u116 116),Z1134,Z1134⟩,⟨Z2332,(R Z7553 u116 116),Z2332,Z2332⟩,Z3172,(R Z5428 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z382 71) 72),Z5970,(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,⟨(R u27 Z1399 27),Z6986,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2585,(R Z7792 u116 116),Z2585,Z2585⟩,Z3339⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z6502,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1606,(R Z7261 u116 116),Z1606,Z1606⟩,(R Z2805 u102 102),Z3823⟩,⟨⟨Z898,Z6768,Z898,Z898⟩,⟨Z2117,Z7436,Z2117,Z2117⟩,(R u121 Z2938 121),Z5204⟩,⟨⟨(R u71 Z1180 71),Z6862,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2406,(R Z7606 u85 85),Z2406,Z2406⟩,Z3201,(R Z5484 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5499 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1196 u85 85),Z6873,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2421,(R (R Z7619 u85 85) u116 116),Z2421,Z2421⟩,Z3206⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z5982,(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨(R u91 Z1423 91),Z7003,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2600,Z7803,Z2600,Z2600⟩,Z3375⟩,⟨⟨(R u14 Z673 14),Z6572,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1626,Z7267,Z1626,Z1626⟩,Z2828,Z3859⟩,⟨⟨Z910,(R Z6775 u116 116),Z910,Z910⟩,⟨(R u98 Z2160 98),Z7453,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2943 121),Z5294⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5648,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1243 72),Z6912,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2443,(R Z7678 u116 116),Z2443,Z2443⟩,Z3260⟩,⟨⟨Z462,Z6072,Z462,Z462⟩,⟨(R Z1499 u85 85),(R Z7027 u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2654,Z7836,Z2654,Z2654⟩,Z3524⟩,⟨⟨(R u14 Z689 14),Z6622,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z7311,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,Z2859,Z4921⟩,⟨⟨(R u27 Z945 27),Z6798,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2229 44),Z7477,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3003 27) 57),Z5356⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1346,Z6935,Z1346,Z1346⟩,⟨Z2469,Z7709,Z2469,Z2469⟩,Z3277⟩,⟨⟨(R Z511 u78 78),Z6282,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1533,Z7194,Z1533,Z1533⟩,(R u37 Z2710 37),Z3614⟩,⟨⟨(R u71 Z770 71),(R Z6718 u85 85),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7366 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2876,(R Z4961 u22 22)⟩,⟨⟨Z1029,Z6820,Z1029,Z1029⟩,⟨(R u101 Z2304 101),Z7509,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121),Z5408⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5857,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1384 91),(R Z6968 u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2525 121),Z7774,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3309⟩,⟨⟨Z605,(R Z6414 u85 85),Z605,Z605⟩,⟨(R u91 Z1580 91),Z7230,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2783,Z3778⟩,⟨⟨(R u72 Z823 72),Z6753,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u36 Z2017 36),(R Z7415 u85 85),(R u36 Z2017 36),(R u36 Z2017 36)⟩,Z2909,Z5035⟩,⟨⟨Z1139,Z6850,Z1139,Z1139⟩,⟨Z2361,Z7565,Z2361,Z2361⟩,Z3182,(R Z5443 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5507 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z6879 u116 116),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2430 u103 103),Z7654,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3214⟩,⟨⟨(R u72 Z393 72),Z5996,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z1427 91),Z7007,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2636,Z7807,Z2636,Z2636⟩,Z3434⟩,⟨⟨(R u14 Z677 14),(R Z6588 u116 116),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1644,Z7271,Z1644,Z1644⟩,Z2834,Z3875⟩,⟨⟨Z921,Z6782,Z921,Z921⟩,⟨(R Z2166 u108 108),Z7458,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2951 57),(R Z5316 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6917,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2447 44),(R Z7684 u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3265⟩,⟨⟨(R u14 Z478 14),Z6094,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1504,(R Z7031 u116 116),Z1504,Z1504⟩,⟨Z2658,Z7840,Z2658,Z2658⟩,Z3547⟩,⟨⟨Z724,Z6666,Z724,Z724⟩,⟨Z1811,(R Z7324 u85 85),Z1811,Z1811⟩,Z2863,Z4940⟩,⟨⟨(R u91 Z977 91),Z6804,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2236 44),Z7481,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3038 91) 121),Z5370⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,Z6941,Z1354,Z1354⟩,⟨Z2477,Z7721,Z2477,Z2477⟩,Z3281⟩,⟨⟨(R u91 Z557 91),Z6326,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1544,Z7199,Z1544,Z1544⟩,(R u101 Z2732 101),Z3668⟩,⟨⟨(R u14 Z780 14),Z6723,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u37 Z1883 37),Z7371,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2887,Z4980⟩,⟨⟨(R Z1039 u116 116),(R Z6825 u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2313 101),(R Z7535 u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121),Z5414⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z5870,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u91 Z1389 91),Z6976,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2541,Z7784,Z2541,Z2541⟩,Z3315⟩,⟨⟨(R Z615 u108 108),(R Z6442 u85 85),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1590 91),Z7240,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2790,Z3811⟩,⟨⟨(R u1 Z842 1),Z6759,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z7426,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,(R u121 Z2930 121),Z5043⟩,⟨⟨(R Z1143 u85 85),Z6854,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2379 u78 78) u102 102),(R (R Z7584 u85 85) u116 116),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,Z3193,(R Z5457 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1230 72),Z6883,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2435,(R Z7663 u116 116),Z2435,Z2435⟩,Z3234⟩,⟨⟨(R u1 Z411 1),Z6008,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R Z7012 u116 116),Z1447,Z1447⟩,⟨(R Z2644 u116 116),Z7811,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3475⟩,⟨⟨(R u14 Z681 14),Z6598,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1654,(R Z7289 u116 116),Z1654,Z1654⟩,Z2845,Z3888⟩,⟨⟨Z926,Z6788,Z926,Z926⟩,⟨Z2214,Z7463,Z2214,Z2214⟩,(R u121 Z2975 121),(R Z5322 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5737,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6923,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2451,Z7700,Z2451,Z2451⟩,Z3269⟩,⟨⟨Z499,Z6204,Z499,Z499⟩,⟨(R u14 Z1512 14),Z7173,(R u14 Z1512 14),(R u14 Z1512 14)⟩,Z2662,Z3564⟩,⟨⟨Z754,(R Z6696 u116 116),Z754,Z754⟩,⟨(R (R Z1817 u97 97) u103 103),Z7344,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2868,Z4946⟩,⟨⟨Z989,(R Z6809 u85 85),Z989,Z989⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z7485 u116 116),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3074,Z5393⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5847,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1358,Z6947,Z1358,Z1358⟩,⟨(R Z2484 u108 108),(R Z7727 u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3288⟩,⟨⟨Z576,Z6354,Z576,Z576⟩,⟨(R Z1550 u78 78),Z7207,(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R Z2748 u85 85),Z3694⟩,⟨⟨(R Z802 u8 8),Z6728,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7375,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,Z2894,Z5003⟩,⟨⟨(R Z1066 u22 22),Z6831,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z2322 101),(R Z7542 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3150 121),(R Z5424 u22 22)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5956,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1393 91),Z6980,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2574,Z7789,Z2574,Z2574⟩,Z3325⟩,⟨⟨(R u14 Z621 14),Z6482,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1597 91),Z7257,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2802 u102 102),Z3817⟩,⟨⟨(R u65 Z872 65),Z6763,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u121 Z2106 121),Z7431,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2934 121),Z5051⟩,⟨⟨Z1148,(R Z6859 u116 116),Z1148,Z1148⟩,⟨Z2401,(R (R Z7601 u85 85) u116 116),Z2401,Z2401⟩,Z3198,(R Z5474 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z1237 72),Z6906,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2439,Z7673,Z2439,Z2439⟩,Z3251⟩,⟨⟨(R u65 Z443 65),Z6022,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1483,Z7022,Z1483,Z1483⟩,⟨(R u36 Z2650 36),Z7815,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3496⟩,⟨⟨(R u14 Z685 14),Z6612,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7301,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2855 u103 103),(R Z4343 u22 22)⟩,⟨⟨Z932,Z6792,Z932,Z932⟩,⟨(R Z2221 u108 108),Z7467,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2979 121),Z5341⟩⟩,⟨⟨⟨Z88,Z5750,Z88,Z88⟩,⟨Z1329,(R Z6928 u116 116),Z1329,Z1329⟩,⟨Z2455,Z7704,Z2455,Z2455⟩,Z3273⟩,⟨⟨(R Z507 u78 78),Z6234,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1522 u22 22),(R Z7189 u85 85),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u36 Z2666 36),Z3593⟩,⟨⟨(R u71 Z761 71),Z6714,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7349 u116 116),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2872,(R Z4955 u22 22)⟩,⟨⟨Z1005,(R Z6815 u85 85),Z1005,Z1005⟩,⟨Z2276,Z7503,Z2276,Z2276⟩,(R (R Z3102 u108 108) u116 116),Z5402⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5851,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1380 91),(R Z6962 u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2490 57),Z7770,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3300⟩,⟨⟨Z586,(R Z6388 u116 116),Z586,Z586⟩,⟨(R u27 Z1559 27),(R Z7219 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2777 u22 22) u38 38),Z3750⟩,⟨⟨Z813,Z6749,Z813,Z813⟩,⟨(R u37 Z1969 37),(R Z7393 u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2901,Z5025⟩,⟨⟨Z1135,Z6836,Z1135,Z1135⟩,⟨(R u14 Z2339 14),(R Z7557 u116 116),(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3173,(R Z5431 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z383 71) 72),Z5972,(R u72 (R u71 Z383 71) 72),(R u72 (R u71 Z383 71) 72)⟩,⟨(R u27 Z1400 27),Z6987,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u98 Z2586 98),(R Z7793 u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3352⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z6504,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1620,Z7262,Z1620,Z1620⟩,Z2806,Z3824⟩,⟨⟨(R Z904 u22 22),Z6770,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u44 Z2130 44),Z7438,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2939 121),(R Z5218 u22 22)⟩,⟨⟨(R u71 Z1182 71),Z6869,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2407,(R Z7607 u85 85),Z2407,Z2407⟩,Z3202,(R Z5490 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5503 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,(R Z6874 u116 116),Z1201,Z1201⟩,⟨Z2424,(R Z7620 u85 85),Z2424,Z2424⟩,Z3207⟩,⟨⟨(R u72 (R u71 Z388 71) 72),Z5984,(R u72 (R u71 Z388 71) 72),(R u72 (R u71 Z388 71) 72)⟩,⟨(R u91 Z1424 91),Z7004,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2618,(R Z7804 u116 116),Z2618,Z2618⟩,Z3376⟩,⟨⟨(R u14 Z674 14),Z6580,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1629,(R Z7268 u116 116),Z1629,Z1629⟩,Z2829,Z3861⟩,⟨⟨Z913,Z6779,Z913,Z913⟩,⟨(R u98 Z2161 98),Z7455,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2944 121),(R Z5313 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1245,(R Z6913 u116 116),Z1245,Z1245⟩,⟨Z2444,Z7680,Z2444,Z2444⟩,Z3262⟩,⟨⟨(R u14 Z465 14),Z6082,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1500,Z7028,Z1500,Z1500⟩,⟨(R u36 Z2655 36),(R Z7837 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3525⟩,⟨⟨(R u14 Z690 14),Z6624,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7312,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,Z2860,Z4933⟩,⟨⟨(R u91 Z967 91),Z6800,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7478,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 (R u27 Z3012 27) 57),Z5359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5813,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1347,Z6937,Z1347,Z1347⟩,⟨Z2471,Z7711,Z2471,Z2471⟩,Z3278⟩,⟨⟨(R u27 Z518 27),Z6314,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1535,Z7196,Z1535,Z1535⟩,(R u37 Z2716 37),Z3616⟩,⟨⟨Z773,Z6719,Z773,Z773⟩,⟨(R u36 Z1837 36),Z7367,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2877,(R Z4962 u22 22)⟩,⟨⟨Z1036,Z6821,Z1036,Z1036⟩,⟨(R u101 Z2307 101),(R Z7518 u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121),Z5409⟩⟩,⟨⟨⟨Z247,Z5858,Z247,Z247⟩,⟨(R u91 Z1385 91),(R Z6969 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2529 121),Z7775,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3311⟩,⟨⟨Z612,(R Z6418 u85 85),Z612,Z612⟩,⟨(R u91 Z1584 91),Z7232,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2784,Z3786⟩,⟨⟨(R Z826 u78 78),Z6755,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2019,(R Z7417 u85 85),Z2019,Z2019⟩,(R Z2910 u116 116),Z5038⟩,⟨⟨Z1140,Z6851,Z1140,Z1140⟩,⟨Z2367,(R Z7570 u85 85),Z2367,Z2367⟩,Z3184,(R Z5447 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z6880 u116 116),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2432 u103 103),(R Z7656 u116 116),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3219⟩,⟨⟨(R u72 Z395 72),Z5998,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1428 91),Z7008,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2639,(R Z7808 u116 116),Z2639,Z2639⟩,Z3456⟩,⟨⟨(R u14 Z678 14),Z6590,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1647,(R Z7279 u116 116),Z1647,Z1647⟩,Z2837,Z3879⟩,⟨⟨Z922,Z6784,Z922,Z922⟩,⟨Z2170,Z7459,Z2170,Z2170⟩,(R u57 Z2953 57),(R Z5318 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5734,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6919 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2448 44),Z7685,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3266⟩,⟨⟨Z488,(R Z6182 u85 85),Z488,Z488⟩,⟨(R u14 Z1506 14),(R Z7032 u116 116),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u36 Z2659 36),(R Z7843 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3550⟩,⟨⟨Z728,(R Z6690 u116 116),Z728,Z728⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z7326 u85 85),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2864,Z4943⟩,⟨⟨(R u91 Z979 91),Z6805,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7482,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 (R u91 Z3040 91) 121),Z5371⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5834,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z6942 u116 116),Z1355,Z1355⟩,⟨Z2481,(R Z7723 u116 116),Z2481,Z2481⟩,Z3282⟩,⟨⟨(R u91 Z558 91),Z6330,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1547 u78 78),Z7200,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u101 Z2734 101),Z3670⟩,⟨⟨(R u14 Z781 14),Z6725,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u37 Z1885 37),Z7372,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2888,Z4987⟩,⟨⟨(R Z1040 u116 116),Z6827,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2316 101),Z7536,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121),Z5415⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5871,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u91 Z1390 91),Z6977,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2554,Z7785,Z2554,Z2554⟩,Z3316⟩,⟨⟨(R Z616 u108 108),Z6458,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1591 91),Z7242,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2792,Z3813⟩,⟨⟨(R u1 Z849 1),(R Z6760 u116 116),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u121 Z2093 121),Z7428,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121),Z5044⟩,⟨⟨(R Z1144 u85 85),Z6855,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2380 u78 78) u102 102),(R Z7597 u85 85),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,Z3194,(R Z5460 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z1233 72),Z6901,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2436 44),Z7664,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3240⟩,⟨⟨(R u65 Z434 65),(R Z6014 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1455,Z7013,Z1455,Z1455⟩,⟨(R Z2645 u116 116),(R Z7812 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3489⟩,⟨⟨(R u14 Z682 14),Z6606,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1656,Z7296,Z1656,Z1656⟩,Z2847,Z4057⟩,⟨⟨Z927,(R Z6789 u116 116),Z927,Z927⟩,⟨(R Z2217 u108 108),(R Z7464 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2976 121),(R Z5323 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6924,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2452 44),(R Z7701 u116 116),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3270⟩,⟨⟨Z500,(R Z6218 u116 116),Z500,Z500⟩,⟨Z1513,Z7176,Z1513,Z1513⟩,(R u36 Z2663 36),Z3570⟩,⟨⟨(R u71 Z755 71),(R Z6698 u116 116),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7345,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2869,Z4948⟩,⟨⟨Z995,(R Z6810 u85 85),Z995,Z995⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7486,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R (R Z3099 u108 108) u116 116),Z5399⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5848,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1377 27),Z6950,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2485,(R Z7728 u116 116),Z2485,Z2485⟩,Z3290⟩,⟨⟨(R u44 Z578 44),Z6366,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1551 u78 78),Z7209,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2753,Z3696⟩,⟨⟨(R u72 Z808 72),Z6729,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u37 Z1959 37),Z7376,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2895,Z5005⟩,⟨⟨(R Z1067 u22 22),Z6833,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2325,Z7544,Z2325,Z2325⟩,Z3158,(R Z5426 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z380 71) 72),Z5962,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,⟨(R u27 Z1397 27),Z6983,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u98 Z2577 98),Z7790,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3326⟩,⟨⟨(R u14 Z628 14),Z6498,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u91 Z1598 91),Z7259,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2803 u102 102),Z3818⟩,⟨⟨(R Z878 u85 85),Z6764,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u121 Z2109 121),Z7432,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2935 121),Z5052⟩,⟨⟨Z1150,Z6860,Z1150,Z1150⟩,⟨Z2403,(R Z7602 u85 85),Z2403,Z2403⟩,Z3199,(R Z5478 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5621,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1238,Z6908,Z1238,Z1238⟩,⟨(R u44 Z2440 44),(R Z7674 u116 116),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3257⟩,⟨⟨(R u65 Z450 65),Z6054,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u85 85),(R Z7023 u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2651,Z7816,Z2651,Z2651⟩,Z3517⟩,⟨⟨(R u14 Z686 14),(R Z6614 u116 116),(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u98 Z1758 98),Z7302,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R Z2856 u103 103),Z4395⟩,⟨⟨Z933,(R Z6793 u85 85),Z933,Z933⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7474,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2980 121),Z5345⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5751,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,Z6930,Z1330,Z1330⟩,⟨Z2463,Z7706,Z2463,Z2463⟩,Z3274⟩,⟨⟨(R Z508 u78 78),(R Z6242 u85 85),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1528,Z7190,Z1528,Z1528⟩,(R u36 Z2667 36),Z3595⟩,⟨⟨(R u71 Z764 71),Z6715,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7362,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2873,(R Z4957 u22 22)⟩,⟨⟨Z1008,(R Z6816 u85 85),Z1008,Z1008⟩,⟨(R u37 Z2278 37),Z7504,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3103 u108 108) u116 116),Z5403⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5852,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1381 91),(R Z6963 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),Z7771,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3302⟩,⟨⟨Z592,Z6394,Z592,Z592⟩,⟨(R u27 Z1560 27),(R Z7221 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2779 u22 22) u38 38),Z3756⟩,⟨⟨(R u72 Z820 72),Z6750,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u37 Z1970 37),Z7403,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2905,Z5029⟩,⟨⟨Z1136,Z6837,Z1136,Z1136⟩,⟨(R Z2350 u38 38),(R Z7561 u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3174,(R Z5432 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z384 71) 72),Z5974,(R u72 (R u71 Z384 71) 72),(R u72 (R u71 Z384 71) 72)⟩,⟨(R u27 Z1404 27),(R Z6988 u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u98 Z2587 98),Z7794,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3353⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z6518 u116 116),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1621,Z7263,Z1621,Z1621⟩,Z2815,Z3825⟩,⟨⟨(R Z905 u22 22),Z6771,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u98 Z2148 98),Z7439,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2940 121),Z5236⟩,⟨⟨(R u71 Z1184 71),(R Z6870 u116 116),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2409,(R (R Z7608 u85 85) u116 116),Z2409,Z2409⟩,Z3203,(R Z5491 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24522 ok24522)
