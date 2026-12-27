import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s32163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 1080969473349779520) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 108863462727728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1135039063399366860)) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365801) (lf 9297942731852075089960) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283796) (lf 8117261023746805940236) (lf 134155184283796) (lf 134155184283796)) (lf 8389566565)) (node (node (lf 12416393365) (lf 954870334661230632) (lf 12416393365) (lf 12416393365)) (node (lf 2023609) (lf 8265096207105371308084) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 96766955749396) (lf 69825364451359) (lf 69825364451359)) (lf 141304224719085)) (node (node (lf 8191210140627843072142) (lf 1135024766928781398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094074925) (lf 135800423866400) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 8117360116132747804708) (lf 1892455) (lf 1892455)) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 1135030261064368224) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 1622135) (lf 876623) (lf 876623)) (lf 9372026984762365821102)) (node (node (lf 792721505079378060) (lf 3473791) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030849705) (lf 1080959575597105196) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272537) (lf 96766418878476) (lf 6510272537) (lf 6510272537)) (lf 1040503)) (node (node (lf 4093911067) (lf 139651063988268) (lf 4093911067) (lf 4093911067)) (node (lf 4362543145) (lf 9372026955618059157562) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 6936696432321592819738) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2089087)) (node (node (lf 106113677861009) (lf 1117024662070427760) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 1112518859728715788) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659625) (lf 1062958375522631728) (lf 128108608659625) (lf 128108608659625)) (lf 9482770504547611443392))) (node (node (node (lf 1630343) (lf 3293533) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 8265006119719660945432) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480269) (lf 1900663) (lf 15906480269) (lf 15906480269)) (lf 141303419347177)) (node (node (lf 117110136283283) (lf 126456924602470) (lf 117110136283283) (lf 117110136283283)) (node (lf 417827) (lf 1080980466318344236) (lf 417827) (lf 417827)) (node (lf 6241869907) (lf 1044956069225005068) (lf 6241869907) (lf 6241869907)) (lf 8523849851)) (node (node (lf 6241624085) (lf 1035935128759353396) (lf 6241624085) (lf 6241624085)) (node (lf 9150449853405299277976) (lf 8265105231896812109908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 120956614574106) (lf 141302345474209) (lf 141302345474209)) (lf 2105473)) (node (node (lf 1351717) (lf 1116979578671136798) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 108861986332698) (lf 17114325179) (lf 17114325179)) (node (lf 8255299691) (lf 130854501072956) (lf 8255299691) (lf 8255299691)) (lf 3260687))) (node (node (node (lf 92369178460292) (lf 3260781) (lf 92369178460292) (lf 92369178460292)) (node (lf 12819243183) (lf 1080950779504066590) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1153057309192093790) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 1144046255204073516) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 140747018862606) (lf 8389402717) (lf 8389402717)) (lf 70926889492573)) (node (node (lf 88521357582479) (lf 1080971125838446656) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 9150593984532266614870) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 8117414157129253093408) (lf 7852630117) (lf 7852630117)) (lf 70926889394241)) (node (node (lf 1026913085091496068) (lf 837765197866680366) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691421873) (lf 10738393120) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792429613) (lf 129757136912476) (lf 68726792429613) (lf 68726792429613)) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1008922874427998292) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602263833815416992) (lf 990888681219186736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69826572574767)) (node (node (lf 927837190414786694) (lf 3187075) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695688745) (lf 8486457129393218813992) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 6051252709085342334988) (lf 122609976533143) (lf 122609976533143)) (lf 7852433461)) (node (node (lf 3959676955) (lf 1135014319756378152) (lf 3959676955) (lf 3959676955)) (node (lf 1564839) (lf 9372026952319524274228) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 13288767508) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653501)) (node (node (lf 4362346527) (lf 1080987068958376032) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899919687724) (lf 2023475) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 128108608643271) (lf 13288898596) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751809))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 1135033559599251558) (lf 15637749925) (lf 15637749925)) (node (lf 1679555) (lf 16577790150) (lf 1679555) (lf 1679555)) (lf 70926084202605)) (node (node (lf 14161191059) (lf 107212585435160) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 1008905279020367916) (lf 132504104607913) (lf 132504104607913)) (node (lf 794709) (lf 103363488743436) (lf 794709) (lf 794709)) (lf 2089207)) (node (node (lf 6241345557) (lf 954870335063883822) (lf 6241345557) (lf 6241345557)) (node (lf 8120639529) (lf 8265105220901695832128) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 8707583863400931000346) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)) (node (node (lf 864779649745617040) (lf 1144050657881211000) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341807) (lf 792714901700608020) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803301) (lf 129754184122416) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 59927477755949) (lf 9150539907251877609496) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 15972810803) (lf 6375989263) (lf 6375989263)) (lf 1153054011731837160)) (node (node (lf 117110136283269) (lf 139651064135806) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466531) (lf 1008923970718318636) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 81373390077966) (lf 14832853203) (lf 14832853203)) (lf 17114833147)) (node (node (lf 1302559) (lf 1144021519816441908) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 8855446078252865290324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 130852219371546) (lf 140752589668512) (lf 140752589668512)) (lf 70927023841345)) (node (node (lf 88253503491431971867082756) (lf 1008898685172187176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 16577151002) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 14765572188) (lf 1941739) (lf 1941739)) (lf 3490073))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 9150539910550412492830) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (lf 2056419)) (node (node (lf 14429642899) (lf 954870333990141982) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9297996778346138517550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218709) (lf 891797398547021844) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 122608365609119) (lf 963886881576763476) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 9298240000213807661152) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 990900780410830880) (lf 128108474425509) (lf 128108474425509)) (lf 70926084087873)) (node (node (lf 1368103) (lf 837768496401563700) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 1112511164489383968) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788191944845590572) (lf 129757271130206) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 1333096279248805926) (lf 1117009265485086804) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 827477) (lf 1112519961656279088) (lf 827477) (lf 827477)) (lf 110621361578709332299202606)) (node (node (lf 88520417992845) (lf 3416479) (lf 88520417992845) (lf 88520417992845)) (node (lf 62126769446957) (lf 9371900844932887904296) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 87970325725196) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114357)) (node (node (lf 120409073901723) (lf 107215269134380) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023591) (lf 8855392020763685584954) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 15570468884) (lf 140202833862815) (lf 140202833862815)) (lf 139104664395965)) (node (node (lf 53330676293657) (lf 1080989267981631588) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 1112473779751305228) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143526599) (lf 15570599972) (lf 131407143526599) (lf 131407143526599)) (lf 141303956250849))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 15637881001) (lf 1135043455203901560) (lf 15637881001) (lf 15637881001)) (node (lf 1794255) (lf 14764925020) (lf 1794255) (lf 1794255)) (lf 13577380161132323242032)) (node (node (lf 7748434236364146507923) (lf 107214061830190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880040) (lf 1135009369000722476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 696345) (lf 990900779068653580) (lf 696345) (lf 696345)) (lf 141303956283625)) (node (node (lf 2214764557) (lf 1116999921649516590) (lf 2214764557) (lf 2214764557)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 8117360110635189665818) (lf 70925010329633) (lf 70925010329633)) (lf 141304358756543)) (node (node (lf 8265006124671624741008) (lf 86871082631198) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341871) (lf 9933086740) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664621465828) (lf 8781641067768174051376) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195149))) (node (node (node (lf 10268844165) (lf 3359079) (lf 10268844165) (lf 10268844165)) (node (lf 59927477723149) (lf 9150593950447406153752) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 17181335680) (lf 13893165199) (lf 13893165199)) (lf 1153054011731804336)) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 1080987063388209196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 96766553096206) (lf 16846151899) (lf 16846151899)) (lf 17114816747)) (node (node (lf 52228882915343) (lf 1116999922454822970) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 9150621005030519259220) (lf 12685107355) (lf 12685107355)) (node (lf 15504023779) (lf 8707854079378573721626) (lf 15504023779) (lf 15504023779)) (lf 70927023743073)) (node (node (lf 99517145063587) (lf 116557896908844) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 127553684004890) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925347) (lf 15973531758) (lf 1925347) (lf 1925347)) (lf 3522845))) (node (node (node (lf 112159850864772) (lf 3441009) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040452263) (lf 9298194927933650157598) (lf 16040452263) (lf 16040452263)) (node (lf 6241820693) (lf 6936642381429482881036) (lf 6241820693) (lf 6241820693)) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 1116999920575774750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466983) (lf 9298239972726016966702) (lf 466983) (lf 466983)) (node (lf 1135030266232520916) (lf 6493974571253223391252) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852565098911132447113276)) (node (node (lf 122606218076303) (lf 1080980471888609364) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 9372081019704308629600) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 15570567200) (lf 134705812644005) (lf 134705812644005)) (lf 141304359002361)) (node (node (lf 11342766243) (lf 954865385248292922) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 11006271524) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091621) (lf 15973810286) (lf 139104396091621) (lf 139104396091621)) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1144031962760986710) (lf 128104447402149) (lf 128104447402149)) (node (lf 963883583311200390) (lf 16577429564) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203773452463)) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678124) (lf 9298275998224501112872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885333) (lf 90169349013516) (lf 8120885333) (lf 8120885333)) (lf 16443547861)) (node (node (lf 119859250946194) (lf 126456924258348) (lf 119859250946194) (lf 119859250946194)) (node (lf 4362543157) (lf 9150620990736868098106) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 1044956069761875988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345000124)) (node (node (lf 123705863954585) (lf 1080990367493259366) (lf 123705863954585) (lf 123705863954585)) (node (lf 138551351550138) (lf 12013633548) (lf 138551351550138) (lf 138551351550138)) (node (lf 9076843046387410583718) (lf 8707854084876131860516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506747171700960))) (node (node (node (lf 2617368583) (lf 3342667) (lf 2617368583) (lf 2617368583)) (node (lf 15704899746) (lf 864774695634173976) (lf 15704899746) (lf 15704899746)) (node (lf 1925339) (lf 14899142750) (lf 1925339) (lf 1925339)) (lf 132507192107185)) (node (node (lf 5704687637) (lf 116561319952468) (lf 5704687637) (lf 5704687637)) (node (lf 1080969475564830864) (lf 1135012667535654956) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120967193) (lf 129751768203276) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284664)) (node (node (lf 6241394701) (lf 878307492533633076) (lf 6241394701) (lf 6241394701)) (node (lf 16711688377) (lf 9372026958916594040896) (lf 16711688377) (lf 16711688377)) (node (lf 8657838113) (lf 8117414153830718210074) (lf 8657838113) (lf 8657838113)) (lf 9445881521099734106302)) (node (node (lf 15235063971) (lf 963857191340261406) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 738675004706947098) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664621465768) (lf 120958896275516) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326221))) (node (node (node (lf 83572548485252) (lf 3539303) (lf 83572548485252) (lf 83572548485252)) (node (lf 11142112670088899641358) (lf 9150341752166807830558) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1071978770998018190) (lf 135805257089116) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023669)) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447573) (lf 1080989262411497516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 122055320911886) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 88521357615255) (lf 963877535526600768) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528610971) (lf 9372026969911710318676) (lf 138001528610971) (lf 138001528610971)) (node (lf 8634112179769926238370) (lf 891809493980413984) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590881)) (node (node (lf 125905424130181) (lf 131951059927084) (lf 125905424130181) (lf 125905424130181)) (node (lf 96716463925156082222497824) (lf 1112492472791433248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68726792478821) (lf 130857454583918) (lf 68726792478821) (lf 68726792478821)) (lf 3277089))) (node (node (node (lf 9961593097067773902854) (lf 3391859) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 954855485616783400) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963860) (lf 5903651734897633214476) (lf 120960574963860) (lf 120960574963860)) (lf 8389599349)) (node (node (lf 10268893333) (lf 878297596123529256) (lf 10268893333) (lf 10268893333)) (node (lf 1515699) (lf 9297996781644673400884) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 1044923084412551188) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 7010483411371519295630) (lf 1008923977362178134) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 9298276037806919712880) (lf 68723839311925) (lf 68723839311925)) (node (lf 1062977070778040484) (lf 1044956070567182368) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358969585)) (node (node (lf 11745419427) (lf 1116994971833925690) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 1112510065246175268) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135039063399416036) (lf 140753461313646) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1116998270368809024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 11811577904) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1957999)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 7822257249148155150376) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 8191048000041778364428) (lf 1761367) (lf 1761367)) (lf 8389566549)) (node (node (lf 12416458905) (lf 1026927928699289640) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 9371900851529957670964) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 8117360107336654782484) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 8191210140077751713934) (lf 1144031966183538774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810925) (lf 135800692301860) (lf 68723570810925) (lf 68723570810925)) (node (lf 13208400242012121219110) (lf 8707655926492527198244) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304358772929))) (node (node (node (lf 106501) (lf 3547567) (lf 106501) (lf 106501)) (node (lf 128104984289445) (lf 1144037460319125600) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 2023622) (lf 876635) (lf 876635)) (lf 9372026984762097385646)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 837768490630152236) (lf 106114751783057) (lf 106114751783057)) (node (lf 991319) (lf 8117360102938608271372) (lf 991319) (lf 991319)) (lf 974951)) (node (node (lf 6241394715) (lf 878300895061114926) (lf 6241394715) (lf 6241394715)) (node (lf 4362543129) (lf 9298276008120105762874) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 87971265249306) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023726687)) (node (node (lf 123705863905425) (lf 1135039060579942512) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592303) (lf 9529876494) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803303) (lf 120958090969136) (lf 136905372803303) (lf 136905372803303)) (lf 9482761497348356702400))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 7896161310237346398232) (lf 26941055082509) (lf 26941055082509)) (node (lf 129757137707148) (lf 2023656) (lf 129757137707148) (lf 129757137707148)) (lf 132507057856689)) (node (node (lf 99516071190661) (lf 131954482741360) (lf 99516071190661) (lf 99516071190661)) (node (lf 417811) (lf 1117009263874179116) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 8707854071681992327180) (lf 6241869851) (lf 6241869851)) (lf 8389615723)) (node (node (lf 6241624077) (lf 1080971125033140276) (lf 6241624077) (lf 6241624077)) (node (lf 1531963) (lf 8855401042256591503444) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 122056126218266) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 29140078370853) (lf 1134993977180651550) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 10335182874) (lf 12819226783) (lf 12819226783)) (node (lf 16040960235) (lf 140750105870396) (lf 16040960235) (lf 16040960235)) (lf 3293455))) (node (node (node (lf 106507) (lf 3309933) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 1144001175226777630) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 135805659840622) (lf 14430134419) (lf 14430134419)) (lf 2056439)) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 1135043453861691436) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369941) (lf 5903651739295679725588) (lf 8389369941) (lf 8389369941)) (lf 70926889492541)) (node (node (lf 122606352326807) (lf 1116999922857476160) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 9372081014206750490710) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 1044938478380875808) (lf 7315693605) (lf 7315693605)) (lf 70926621089889)) (node (node (lf 8412526037914533249156) (lf 954858788178526254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421857) (lf 16577200160) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314408036) (lf 130856648556636) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424553)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 1026937272937513044) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630403) (lf 1112510066051481648) (lf 1630403) (lf 1630403)) (lf 69826438291503)) (node (node (lf 927837191354318991) (lf 3219847) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 62126769446959) (lf 8855392010868080934952) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 6493974566855176880140) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980582645)) (node (node (lf 6107160603) (lf 1144021519011135528) (lf 6107160603) (lf 6107160603)) (node (lf 1564823) (lf 8855301948771138011194) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 990900779605524500) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224522429)) (node (node (lf 53330676293663) (lf 1117015865977405536) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187765) (lf 135804450734131) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407277777095) (lf 1071965573972082724) (lf 131407277777095) (lf 131407277777095)) (lf 141304224686305))) (node (node (node (lf 1220741) (lf 3293509) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1117024658647875696) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 140750776959027) (lf 1794253) (lf 1794253)) (lf 62129856946225)) (node (node (lf 10403111059) (lf 107212988088350) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 1135006070465789996) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967253) (lf 8117414146134136815628) (lf 8120967253) (lf 8120967253)) (lf 2023655)) (node (node (lf 4093861901) (lf 1008913530592428078) (lf 4093861901) (lf 4093861901)) (node (lf 8120639513) (lf 8855446067257749012544) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 90170288537626) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951)) (node (node (lf 1008894837821472912) (lf 1144052856904466556) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341791) (lf 1112485874916261908) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388457) (lf 130853695766576) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 8265105198911463276568) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 15973376110) (lf 7449731087) (lf 7449731087)) (lf 9445818464107210014896)) (node (node (lf 810731505810817156) (lf 878294296514854936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 1080981565829988396) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 84671925010446) (lf 16846135515) (lf 16846135515)) (lf 16980599019)) (node (node (lf 18144022454287) (lf 878307492936286266) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819341499) (lf 9150593983432754987092) (lf 12819341499) (lf 12819341499)) (node (lf 140752589652128) (lf 140747824168986) (lf 140752589652128) (lf 140752589652128)) (lf 70927023808625)) (node (node (lf 88255274378863047984037892) (lf 1134999474738790440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 990876586591281178) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040943843) (lf 14899789918) (lf 16040943843) (lf 16040943843)) (lf 3162395))) (node (node (node (lf 1206988890263601156) (lf 3285391) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458762415) (lf 9298113863140357341214) (lf 131404458762415) (lf 131404458762415)) (node (lf 761941) (lf 5682263784414951669772) (lf 761941) (lf 761941)) (lf 2056403)) (node (node (lf 10671546503) (lf 963877533244899358) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 8265006131814288850990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717709) (lf 84672327663636) (lf 139103053717709) (lf 139103053717709)) (lf 114852675792889672658419772)) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124085) (lf 9372026976508780085344) (lf 4094124085) (lf 4094124085)) (node (lf 130307497681061) (lf 127556637687840) (lf 130307497681061) (lf 130307497681061)) (lf 116061638510497148659695712)) (node (node (lf 3154452519) (lf 864790094165835828) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 127554086658080) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314358828) (lf 130856782774366) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 1333096279248805924) (lf 1135023663994601556) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 178127595274244) (lf 12616958003) (lf 178127595274244) (lf 178127595274244)) (lf 140203907735783)) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 62126769446953) (lf 8855446054063609479208) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 8117288045344570212364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549861)) (node (node (lf 102265185853586) (lf 116561319460908) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023575) (lf 9150539925943575281722) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 129752305074196) (lf 122610245099679) (lf 122610245099679)) (lf 139104127525053)) (node (node (lf 10625756967207516225560) (lf 1117018065000661092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 105565801365684) (lf 1112477078286237708) (lf 105565801365684) (lf 105565801365684)) (node (lf 131407143297191) (lf 129753378816036) (lf 131407143297191) (lf 131407143297191)) (lf 141303956250817))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 1144050654458658936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925327) (lf 16577691740) (lf 1925327) (lf 1925327)) (lf 1657395039200722992)) (node (node (lf 1220629) (lf 107214464483380) (lf 1220629) (lf 1220629)) (node (lf 1080961229026295952) (lf 1008911876090232876) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120868889) (lf 120955675049996) (lf 8120868889) (lf 8120868889)) (lf 141303956185273)) (node (node (lf 4093911061) (lf 1135014320159031342) (lf 4093911061) (lf 4093911061)) (node (lf 16711622837) (lf 8855464081656258527296) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 1044931880908357658) (lf 8657838173) (lf 8657838173)) (lf 140204578824415)) (node (node (lf 1008911880453030032) (lf 783713206245113886) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8523341855) (lf 16577101844) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052579048063144) (lf 9445795912016963928112) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244301))) (node (node (node (lf 11342651525) (lf 3408231) (lf 11342651525) (lf 11342651525)) (node (lf 1433647) (lf 9372026936926361485336) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 17180917879) (lf 16040845519) (lf 16040845519)) (lf 1153054011597586608)) (node (node (lf 954862087049461892) (lf 878307490654584856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 1117015860944044076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070875) (lf 103363622961166) (lf 14967070875) (lf 14967070875)) (lf 17114816731)) (node (node (lf 52228882882575) (lf 1135014320964337722) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 9298194957620464107604) (lf 16845873339) (lf 16845873339)) (node (lf 15772459235) (lf 6936714450018637217824) (lf 15772459235) (lf 15772459235)) (lf 70927023743041)) (node (node (lf 125905424130211) (lf 117657408553004) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 135805256548378) (lf 70922862567457) (lf 70922862567457)) (node (lf 2056427) (lf 17181491328) (lf 2056427) (lf 2056427)) (lf 3359007))) (node (node (node (lf 13691388045) (lf 3457393) (lf 13691388045) (lf 13691388045)) (node (lf 12819226767) (lf 9150666011339979096094) (lf 12819226767) (lf 12819226767)) (node (lf 121510330785941) (lf 81373255860236) (lf 121510330785941) (lf 121510330785941)) (lf 1728691)) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1253401) (lf 1253401)) (node (lf 516135) (lf 9298276001523035996206) (lf 516135) (lf 516135)) (node (lf 1135030266232520908) (lf 6936696429023057936404) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 114852675792886373586534460)) (node (node (lf 122608365592731) (lf 1117009268907638868) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389107771) (lf 9298240003512342544486) (lf 8389107771) (lf 8389107771)) (node (lf 134706081079461) (lf 129753110380576) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002353)) (node (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 12013830180) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057823949) (lf 17181769856) (lf 132507057823949) (lf 132507057823949)) (lf 3326257)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 1026943870007279712) (lf 11879653543) (lf 11879653543)) (node (lf 1035941177349128326) (lf 1112510066856788028) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9372026984762366017742)) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661736) (lf 9372062974519473537064) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167513) (lf 8117306059743079727116) (lf 5839167513) (lf 5839167513)) (lf 16443547829)) (node (node (lf 981886983952621714) (lf 131954482479148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 9298194943326812946490) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 8707854076080038838292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513899808129212)) (node (node (lf 106113677910161) (lf 1117019164512288870) (lf 106113677910161) (lf 106113677910161)) (node (lf 138551150198964) (lf 16577036300) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870067985174806694) (lf 103365904662576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700928))) (node (node (node (lf 1171591) (lf 3195229) (lf 1171591) (lf 1171591)) (node (lf 15704998062) (lf 954846689523761176) (lf 15704998062) (lf 15704998062)) (node (lf 1053962173398220994) (lf 16577708126) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 141303419363561)) (node (node (lf 83418980840614172431630340) (lf 117660831580246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1144019866924613676) (lf 1466419) (lf 1466419)) (node (lf 991257) (lf 130851279847436) (lf 991257) (lf 991257)) (lf 1121531563521933496)) (node (node (lf 6241624097) (lf 954870335466537012) (lf 6241624097) (lf 6241624097)) (node (lf 12416524441) (lf 9298276011418640646208) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 1044938477978222618) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 1008893187614048286) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 792718200235491354) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664621449384) (lf 122058407919676) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162383))) (node (node (node (lf 92368641507460) (lf 3178861) (lf 92368641507460) (lf 92368641507460)) (node (lf 11142328850567662002214) (lf 963857187447603230) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 1112518865097424988) (lf 14430150867) (lf 14430150867)) (lf 2056437)) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 1135032458745249836) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 15570419726) (lf 8389369947) (lf 8389369947)) (lf 2072701)) (node (node (lf 88521357615247) (lf 1008913531800387648) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 9298276022413756923988) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 96767761055776) (lf 1876069) (lf 1876069)) (lf 70926889590849)) (node (node (lf 125906229436549) (lf 136349106503724) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 108862388985888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930661) (lf 1071986466974711916) (lf 68727060930661) (lf 68727060930661)) (lf 3227941))) (node (node (node (lf 9961593105863866925062) (lf 3252619) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 1008898681950535720) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 6051225687487578062860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131109)) (node (node (lf 10805780631) (lf 878300894658461736) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 8265006135112823734324) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 8707583860102396117012) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 8191075032088930599054) (lf 1026938375871692886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362575917) (lf 9372063014101892137072) (lf 4362575917) (lf 4362575917)) (node (lf 1099005867797004452) (lf 8707854082677108604960) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358969569)) (node (node (lf 15503515811) (lf 1135009370343440442) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 999889283538378788) (lf 141300197695649) (lf 141300197695649)) (node (lf 1080994218402152652) (lf 9445795936206219739228) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473717))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 1135012668878323776) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 12013928496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826572574823)) (node (node (lf 783713206245908614) (lf 3473785) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62125695688749) (lf 9150422822457658785832) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631495) (lf 1044919785340747788) (lf 122609976631495) (lf 122609976631495)) (lf 8389566517)) (node (node (lf 828750302635278484) (lf 1080971124227833896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 9298167918430513791028) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186958) (lf 103364025614356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719037)) (node (node (lf 1318945) (lf 1026943873429831776) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 135801497608240) (lf 8389107765) (lf 8389107765)) (node (lf 1612353544697692198) (lf 103365099356196) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 141304224751857))) (node (node (node (lf 172037) (lf 3178821) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1117018061578109028) (lf 12416524453) (lf 12416524453)) (node (lf 1486246157188972554) (lf 120959567364147) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 864790088797028396) (lf 132504104607919) (lf 132504104607919)) (node (lf 712729) (lf 1044931879968833548) (lf 712729) (lf 712729)) (lf 974935)) (node (node (lf 1812111373) (lf 878304193596047406) (lf 1812111373) (lf 1812111373)) (node (lf 8120705081) (lf 9372062984415078187066) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 8117288053041151606810) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966)) (node (node (lf 123708011454617) (lf 1144046259834699888) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 12013649934) (lf 4362592287) (lf 4362592287)) (node (lf 132506789404841) (lf 122057602613296) (lf 132506789404841) (lf 132506789404841)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 15839158380) (lf 1695823) (lf 1695823)) (lf 141303419347121)) (node (node (lf 117108257235077) (lf 136352529252472) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482931) (lf 1135023662652096556) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 9445723834631716569100) (lf 6376087579) (lf 6376087579)) (lf 8389615675)) (node (node (lf 10478164998020239933460) (lf 1116999922052169780) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 11584834534455804051482) (lf 9150548947436481200212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709958095008) (lf 15570518042) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841393)) (node (node (lf 55528894308389) (lf 1144001176435408926) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 12013748250) (lf 17114325167) (lf 17114325167)) (node (lf 15906726115) (lf 1044956072446230588) (lf 15906726115) (lf 15906726115)) (lf 3326223))) (node (node (node (lf 122891) (lf 3342701) (lf 122891) (lf 122891)) (node (lf 16040468655) (lf 9297942726354516951070) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 140753058660403) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 14429659287) (lf 878300893987373086) (lf 14429659287) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 1144050653250650156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839492374438441861204) (lf 6051225691885624573972) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889361469)) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575931) (lf 9298185957018279116896) (lf 4362575931) (lf 4362575931)) (node (lf 13134604257418382426148) (lf 8707709967489032486944) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926621089857)) (node (node (lf 1026919682161262724) (lf 1008901983707070510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744829) (lf 990879885126164512) (lf 141300197744829) (lf 141300197744829)) (node (lf 13429734148749317144620) (lf 140752253354076) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 1035944472192270420) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728707) (lf 127555160399920) (lf 1728707) (lf 1728707)) (lf 110620845065368920025317422)) (node (node (lf 927837191354310790) (lf 3375485) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416605737) (lf 9150539916047970631720) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951382) (lf 6936696424625011425292) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405)) (node (node (lf 85232590957989897410068490) (lf 107214463729708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023615) (lf 9298023806540972556346) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 120956211920916) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527069)) (node (node (lf 4362346521) (lf 1135030264486920288) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472891) (lf 16577790003) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407277777063) (lf 120957285662756) (lf 131407277777063) (lf 131407277777063)) (lf 141304224686273))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 1135039057157390448) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925325) (lf 14764703795) (lf 1925325) (lf 1925325)) (lf 70926084202545)) (node (node (lf 14161207443) (lf 107213659177000) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 864793387331960876) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510256153) (lf 1044938477038698508) (lf 6510256153) (lf 6510256153)) (lf 2023639)) (node (node (lf 6241345549) (lf 1026927929101942830) (lf 6241345549) (lf 6241345549)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 8707601877799440515098) (lf 8657838175) (lf 8657838175)) (lf 141304358887647)) (node (node (lf 1008911880453079192) (lf 954846693550620696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 9932529684) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 140749300564016) (lf 136904835899561) (lf 136904835899561)) (lf 3383707))) (node (node (node (lf 10268844167) (lf 3457381) (lf 10268844167) (lf 10268844167)) (node (lf 33538124849165) (lf 8855401009271242670104) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 16577839214) (lf 14966972615) (lf 14966972615)) (lf 1085498367919587504)) (node (node (lf 954846693886673028) (lf 107212584615960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 1144031961552699436) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 87970459942926) (lf 14832853147) (lf 14832853147)) (lf 16980599003)) (node (node (lf 52229017165851) (lf 954870335869190202) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 9298185950421209350228) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 8191345245313766752282) (lf 6913040483) (lf 6913040483)) (lf 70927023808609)) (node (node (lf 88255274414894044026257412) (lf 95667175669804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862583857) (lf 1112510064575086618) (lf 70922862583857) (lf 70922862583857)) (node (lf 16846282987) (lf 1900742) (lf 16846282987) (lf 16846282987)) (lf 3195163))) (node (node (node (lf 9664831620) (lf 3309935) (lf 9664831620) (lf 9664831620)) (node (lf 131403519221903) (lf 8412724190796216795166) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820693) (lf 5903624713299868942348) (lf 6241820693) (lf 6241820693)) (lf 2056371)) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 8855392014166615818286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9298167940976811344076) (lf 8117261028144852451348) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658288700)) (node (node (lf 122606218076311) (lf 1026937276360065108) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 9298276029010826690656) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 120957017227296) (lf 134706081112293) (lf 134706081112293)) (lf 116061638510497148122693696)) (node (node (lf 6912548903) (lf 1135006071808557108) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 792723697793630244) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104396091627) (lf 140752387571806) (lf 139104396091627) (lf 139104396091627)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 1144030863249358932) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044231) (lf 12617932860) (lf 127008023044231) (lf 127008023044231)) (lf 132507192058031)) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 11215908654132681343016) (lf 9298194933431208296488) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272597) (lf 1044923083875680268) (lf 6510272597) (lf 6510272597)) (lf 16980549845)) (node (node (lf 119857371898002) (lf 123158389325868) (lf 119857371898002) (lf 119857371898002)) (node (lf 9076653869361316282518) (lf 9298113878533520130106) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 130851816718356) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131228)) (node (node (lf 88521357598865) (lf 1135032463510175844) (lf 88521357598865) (lf 88521357598865)) (node (lf 1135012671898730676) (lf 1112479277309526028) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9076870068535266394310) (lf 130852890460196) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956119745))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 12550791331) (lf 1144052853481914492) (lf 12550791331) (lf 12550791331)) (node (lf 1794243) (lf 14898937907) (lf 1794243) (lf 1794243)) (lf 132507192107241)) (node (node (lf 3556974613) (lf 107214867136570) (lf 3556974613) (lf 3556974613)) (node (lf 1080969475564880016) (lf 1080969471201902636) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 991329) (lf 122055186694156) (lf 991329) (lf 991329)) (lf 1153058410315284712)) (node (node (lf 6241394709) (lf 1144021519413788718) (lf 6241394709) (lf 6241394709)) (node (lf 12953526441) (lf 9150666030031676768320) (lf 12953526441) (lf 12953526441)) (node (lf 6510321697) (lf 891816090647625754) (lf 6510321697) (lf 6510321697)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 864777999537930270) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 990890334245060628) (lf 12953575611) (lf 12953575611)) (node (lf 1080992019110461608) (lf 13289095228) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260685))) (node (node (node (lf 11342651537) (lf 3424615) (lf 11342651537) (lf 11342651537)) (node (lf 26941189316623) (lf 7822176178857304195102) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 17181892736) (lf 14966972559) (lf 14966972559)) (lf 1007733)) (node (node (lf 954862087250813060) (lf 954870333587488792) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568007182266614972436) (lf 1135030259721961516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 13288718350) (lf 14698569883) (lf 14698569883)) (lf 17114816699)) (node (node (lf 86441664369572614550798358) (lf 1144021520219095098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 138001394393243) (lf 9150666041026793046100) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789603) (lf 90170691190816) (lf 15369789603) (lf 15369789603)) (lf 70927023611969)) (node (node (lf 125906229436579) (lf 123154966773804) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862534705) (lf 1153006175592538138) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941613) (lf 999920076843630684) (lf 1941613) (lf 1941613)) (lf 3490079))) (node (node (node (lf 13691363460) (lf 3482023) (lf 13691363460) (lf 13691363460)) (node (lf 16040583343) (lf 9298239963929923944478) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206549) (lf 8117234002149041668108) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056518695862450)) (node (node (lf 2214797333) (lf 1144021518340046878) (lf 2214797333) (lf 2214797333)) (node (lf 319511) (lf 9372080992216517935150) (lf 319511) (lf 319511)) (node (lf 1135028616763703500) (lf 87970862596116) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224768237)) (node (node (lf 122606218043535) (lf 1135023667417153620) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 9298276032309361573990) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611234) (lf 130852622024736) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002337)) (node (node (lf 11342766215) (lf 1026922979286351930) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 11006828580) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127590605) (lf 130857722298476) (lf 139104127590605) (lf 139104127590605)) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637749927) (lf 1080987065535823968) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 1622067) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372026984762366017710)) (node (node (lf 97317584773261) (lf 3408255) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783081) (lf 954858784151683116) (lf 106114751783081) (lf 106114751783081)) (node (lf 794711) (lf 1044925282898968588) (lf 794711) (lf 794711)) (lf 16443416757)) (node (node (lf 2214813717) (lf 136352529055788) (lf 2214813717) (lf 2214813717)) (node (lf 3825639449) (lf 9150666026733141884986) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 9445723839029763080212) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9335178535360133824700)) (node (node (lf 123705863954577) (lf 1135033563021803622) (lf 123705863954577) (lf 123705863954577)) (node (lf 138551351550132) (lf 1112510063635562508) (lf 138551351550132) (lf 138551351550132)) (node (lf 132506789404901) (lf 8707709976285125509168) (lf 132506789404901) (lf 132506789404901)) (lf 9482770506747171569856))) (node (node (node (lf 1237127) (lf 3244381) (lf 1237127) (lf 1237127)) (node (lf 15704998050) (lf 1008889885857513496) (lf 15704998050) (lf 15704998050)) (node (lf 15906611405) (lf 1900595) (lf 15906611405) (lf 15906611405)) (lf 132507192074417)) (node (node (lf 99516071190675) (lf 123158389719136) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 1026937269984591916) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 140746884644876) (lf 1794139) (lf 1794139)) (lf 1153058410315186360)) (node (node (lf 4093812749) (lf 1008913530995081268) (lf 4093812749) (lf 4093812749)) (node (lf 16711622825) (lf 9372062987713613070400) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 13288816666) (lf 123710025212065) (lf 123710025212065)) (lf 9445881518900173848766)) (node (node (lf 15235080355) (lf 1026907586123563038) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 1112485875318915098) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 15570796604) (lf 1925227) (lf 1925227)) (lf 3211535))) (node (node (node (lf 92369178378372) (lf 3195245) (lf 92369178378372) (lf 92369178378372)) (node (lf 91277957943850287122137102) (lf 1008893184392396830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 127558247759923) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 5838725143) (lf 1080971123154092056) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 1117024657037197356) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057749) (lf 129751902421006) (lf 68725987057749) (lf 68725987057749)) (lf 68727732019293)) (node (node (lf 105014166282395) (lf 1026927930309902400) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 9372062998708729348180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693667) (lf 8707655924293503942688) (lf 7315693667) (lf 7315693667)) (lf 70926889525345)) (node (node (lf 810740302977712260) (lf 138548129792044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 96718788228421268288241696) (lf 10737836064) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722662957) (lf 122060555403356) (lf 62129722662957) (lf 62129722662957)) (lf 3309861))) (node (node (node (lf 9961593105864873598986) (lf 3375481) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8781505959783715618958) (lf 7822203205952626606120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134154714497172) (lf 6936669403027247153164) (lf 134154714497172) (lf 134154714497172)) (lf 8121131093)) (node (node (lf 10805780629) (lf 878304193193394216) (lf 10805780629) (lf 10805780629)) (node (lf 1515687) (lf 8855301945472603127860) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 6493992585651732906004) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)) (node (node (lf 8191210140627843104918) (lf 1080981571400237142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 9372081028500401651824) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260004) (lf 6936768495413189017636) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358969537)) (node (node (lf 11745419399) (lf 1144016569598197818) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 127554355093540) (lf 141300197630113) (lf 141300197630113)) (lf 1135039063399416012) (lf 3506485))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3473719) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 26940786663461) (lf 1144019868133081152) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933327044768) (lf 16577331248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129856897071)) (node (node (lf 927828394321764486) (lf 3539321) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622121) (lf 8265006128515753967656) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 8707556834106585333772) (lf 118211661586583) (lf 118211661586583)) (lf 7852564533)) (node (node (lf 1269787) (lf 1116999921246863400) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 9371954894725486215220) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 8117414150532183326740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653533)) (node (node (lf 2214846489) (lf 1035951072684589152) (lf 2214846489) (lf 2214846489)) (node (lf 8389107757) (lf 16577511475) (lf 8389107757) (lf 8389107757)) (node (lf 131407277777123) (lf 8707709969688055742500) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751841))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 1135032460087623780) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695949) (lf 15570878515) (lf 1695949) (lf 1695949)) (lf 1974385)) (node (node (lf 10403094675) (lf 3277185) (lf 10403094675) (lf 10403094675)) (node (lf 106114751733905) (lf 954862082686615596) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885273) (lf 8707655913298387664908) (lf 8120885273) (lf 8120885273)) (lf 2040055)) (node (node (lf 4093861909) (lf 878307492130979886) (lf 4093861909) (lf 4093861909)) (node (lf 3825541145) (lf 9372080998813587701818) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 1044923084815204378) (lf 6510338141) (lf 6510338141)) (lf 115457138711704186634616894)) (node (node (lf 123708011454609) (lf 1135043458626453624) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523358271) (lf 16577052686) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915945) (lf 15570698288) (lf 136904835915945) (lf 136904835915945)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3342687) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350157) (lf 8855392002071987912728) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 16577822828) (lf 7449862223) (lf 7449862223)) (lf 141303419314353)) (node (node (lf 117110136316053) (lf 138551552508028) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 1144030862041055276) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1062977064804384780) (lf 14967087323) (lf 14967087323)) (lf 8523833403)) (node (node (lf 10478164998020239933452) (lf 1135014320561684532) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 11585104751533025091634) (lf 8412724220483030745172) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1153045214564941984) (lf 129752707727386) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841377)) (node (node (lf 55528894341157) (lf 837761899331797032) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 10335739930) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 8707854098070271393852) (lf 16846266603) (lf 16846266603)) (lf 3227925))) (node (node (node (lf 221195) (lf 3162479) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 8855392005370522796062) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 1112519965682810988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023635)) (node (node (lf 10671546515) (lf 878307491057238046) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 1144052852273938476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053766869) (lf 6936669407425293664276) (lf 139103053766869) (lf 139103053766869)) (lf 68727329366109)) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 9150666047623862812768) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 13288865824) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785)) (node (node (lf 1026919682362613892) (lf 1135002773273673774) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115691323553) (lf 1112510064977739808) (lf 106115691323553) (lf 106115691323553)) (node (lf 13429788193594314407980) (lf 15571075166) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019300) (lf 1080980468466057300) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1859779) (lf 1112518862144634928) (lf 1859779) (lf 1859779)) (lf 110621361578709332567638062)) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672361) (lf 9298113868637915480104) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 891800696545083404) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114389)) (node (node (lf 102815008776339) (lf 107214866432044) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 7896161328929044070458) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 122055723565076) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527037)) (node (node (lf 6510092321) (lf 1144037463741677664) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021045) (lf 806229005090111500) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 122056797306916) (lf 128108608413863) (lf 128108608413863)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 15637815465) (lf 1144046256412147824) (lf 15637815465) (lf 15637815465)) (node (lf 1695939) (lf 14765416540) (lf 1695939) (lf 1695939)) (lf 70926084186161)) (node (node (lf 14161240211) (lf 13087408172) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912512144) (lf 954865381221548076) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 991317) (lf 13288701964) (lf 991317) (lf 991317)) (lf 13872528070710259515448)) (node (node (lf 6241624091) (lf 1080971124630487086) (lf 6241624091) (lf 6241624091)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 96767358402586) (lf 6510338081) (lf 6510338081)) (lf 141304358887615)) (node (node (lf 1008911880453079184) (lf 756691608480841758) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4228243487) (lf 12013699092) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803241) (lf 1044956071640924208) (lf 136905372803241) (lf 136905372803241)) (lf 3178765))) (node (node (node (lf 11342651527) (lf 3539301) (lf 11342651527) (lf 11342651527)) (node (lf 59926403915789) (lf 9150548914451132366872) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 17180917811) (lf 16040714439) (lf 16040714439)) (lf 1153054011731837104)) (node (node (lf 954862087250813074) (lf 878297595049787416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661720085) (lf 1026943867054456876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 90169483231246) (lf 14967070931) (lf 14967070931)) (lf 16980598971)) (node (node (lf 52229017165839) (lf 1008913531397734458) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001528627387) (lf 8855473099850629562452) (lf 138001528627387) (lf 138001528627387)) (node (lf 7181492323) (lf 1044956070164529178) (lf 7181492323) (lf 7181492323)) (lf 70927023808577)) (node (node (lf 88255274414894044227608580) (lf 102264245534764) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 1112511164086730778) (lf 35738221944865) (lf 35738221944865)) (node (lf 1958123) (lf 15839314028) (lf 1958123) (lf 1958123)) (lf 3490077))) (node (node (node (lf 112159850864772) (lf 3342703) (lf 112159850864772) (lf 112159850864772)) (node (lf 11745419407) (lf 9371954882630858309662) (lf 11745419407) (lf 11745419407)) (node (lf 696341) (lf 6051198665889813790732) (lf 696341) (lf 696341)) (lf 1859795)) (node (node (lf 14429642887) (lf 1026927928028200990) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 9150539919346505515054) (lf 516153) (lf 516153)) (node (lf 1008927827197329612) (lf 6051252713483388846100) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 114852675792889672121417788)) (node (node (lf 105014032031887) (lf 1035944475614822484) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124077) (lf 9372063005305799114848) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132901) (lf 122056528871456) (lf 130307766132901) (lf 130307766132901)) (lf 116061638501487749844697152)) (node (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728441) (lf 108862657421348) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104127639781) (lf 15839592556) (lf 139104127639781) (lf 139104127639781)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1008923973939626070) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575865442498) (lf 12617441340) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140203907735727)) (node (node (lf 97317584773263) (lf 3539325) (lf 97317584773263) (lf 97317584773263)) (node (lf 11216124826914795126824) (lf 9298239969427482083368) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 712789) (lf 8707583855704349605900) (lf 712789) (lf 712789)) (lf 16980549813)) (node (node (lf 119859250970779) (lf 125357412614188) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 140747421515796) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131196)) (node (node (lf 106113677910169) (lf 1144039662764933220) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671898730676) (lf 1112492471449255948) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9076870068535266394278) (lf 140748495257636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303419248833))) (node (node (node (lf 1543626759) (lf 3293515) (lf 1543626759) (lf 1543626759)) (node (lf 12483674274) (lf 810731499300421656) (lf 12483674274) (lf 12483674274)) (node (lf 1925315) (lf 14899634270) (lf 1925315) (lf 1925315)) (lf 141303419363565)) (node (node (lf 5704458261) (lf 107215269789760) (lf 5704458261) (lf 5704458261)) (node (lf 8855301943827497287824) (lf 1116998268757737516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 794649) (lf 15570403340) (lf 794649) (lf 794649)) (lf 9445854497302812360888)) (node (node (lf 4093911053) (lf 878304193998700596) (lf 4093911053) (lf 4093911053)) (node (lf 12953526425) (lf 9298239982621621616704) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 103364428267546) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 954849992085504030) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 720660606197432346) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425576) (lf 990900782289879100) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293453))) (node (node (node (lf 756688309946728580) (lf 3457383) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 61026184060943) (lf 8264898036627138740254) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714383) (lf 127558113525811) (lf 16040714383) (lf 16040714383)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1144037459110920236) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 120955809267726) (lf 16846119067) (lf 16846119067)) (lf 16846119099)) (node (node (lf 86441664369572614550765582) (lf 954870336271843392) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 9298239993616737894484) (lf 12819325083) (lf 12819325083)) (node (lf 15504007331) (lf 8117306070738196004896) (lf 15504007331) (lf 15504007331)) (lf 70926889590897)) (node (node (lf 125906229469349) (lf 125353990062124) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 1112485875721568288) (lf 70922862469153) (lf 70922862469153)) (node (lf 68727060930667) (lf 129757942956140) (lf 68727060930667) (lf 68727060930667)) (lf 3211553))) (node (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 9372080983420424912926) (lf 16040452239) (lf 16040452239)) (node (lf 134155184283858) (lf 1044916486805815308) (lf 134155184283858) (lf 134155184283858)) (lf 2007157)) (node (node (lf 10330428900450345598996) (lf 107213658357800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 7084387492795500675124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232471756) (lf 8117288049742616723476) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224768221)) (node (node (lf 122608365592719) (lf 1144030866671910996) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575925) (lf 9372081023002843512934) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041039229092) (lf 140748226822176) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002305)) (node (node (lf 15503532199) (lf 1080966174814896186) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 16577232932) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298240007368016167116) (lf 140753327095916) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391797)))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222821) (lf 1117015862554853472) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489704943750) (lf 1622195) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462)) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 97318524493969) (lf 1008901980485435436) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120967255) (lf 8707601870102859120652) (lf 8120967255) (lf 8120967255)) (lf 991351)) (node (node (lf 2214813709) (lf 138551552344108) (lf 2214813709) (lf 2214813709)) (node (lf 8120639541) (lf 9298239979323086733370) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 6051252716781923729434) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872510601273245884)) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 135805256433676) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 13288996912) (lf 136904835916005) (lf 136904835916005)) (lf 9482770506746634698944))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 128655344124066) (lf 1080947480969183256) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738445) (lf 1900723) (lf 14832738445) (lf 14832738445)) (lf 141303419363505)) (node (node (lf 117108257235091) (lf 125357412974692) (lf 117108257235091) (lf 117108257235091)) (node (lf 483379) (lf 1035944469373550636) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 8191345237617185357836) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 6241296397) (lf 1026927929504596020) (lf 6241296397) (lf 6241296397)) (node (lf 16711622809) (lf 9372081002112122585152) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 990900780008177690) (lf 141302345490593) (lf 141302345490593)) (lf 9408965512754617893054)) (node (node (lf 1859747) (lf 1080950781652107294) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 1112492472388780058) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939)) (lf 3244303))) (node (node (node (lf 92369178460294) (lf 3244397) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879702695) (lf 1026907583170314270) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1112519964743286878) (lf 14295916691) (lf 14295916691)) (lf 2007251)) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 1135039055815114796) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749)) (lf 70926889558109)) (node (node (lf 122606352326811) (lf 1035935129564659776) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 9372081013107238862932) (lf 1548349) (lf 1548349)) (node (lf 6778806309) (lf 103364830920736) (lf 6778806309) (lf 6778806309)) (lf 70926889525313)) (node (node (lf 1026919682362613922) (lf 139647641436204) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 96718788228421268019740704) (lf 12013797408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930605) (lf 15571058780) (lf 68727060930605) (lf 68727060930605)) (lf 3326245))) (node (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 8264925063722461151272) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 84671790792716) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131061)) (node (node (lf 101715631349909) (lf 878307491728326696) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 9298023803242437673012) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 90169885884436) (lf 69825498701855) (lf 69825498701855)) (lf 139105067049149)) (node (node (lf 8191210140627843104910) (lf 1117010368419266646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389140541) (lf 9372081032898448162936) (lf 8389140541) (lf 8389140541)) (node (lf 1099008067021611172) (lf 96768029491236) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304358904033)) (node (node (lf 15503581351) (lf 1008911879311720512) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 846773490995847216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1135037413930598604) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p32163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec27bfc40d087535361638e0c997f256c4b3874d12c5320e6a68cbf025e320a6a6c12b028635327bec15b1e193dee369873a9ef31ba42f34f779c820a627bac27306293dce01d802b00ad3db61dc8f6d03010d7616383bf06b931e663c8137024204ec6404f7184ee382a63ccf71028604bc63c4f71992604ac6924f6f858e0d727b6c2ff07fd123e356848e9ed719d47a4840f08753da61e782989ecf04b409f8d371e0a34127b2c1b704793d8e35987a090ab220c42a4f6184ee3c723f9c8190fe53d7e19881e28fab21243ea4f5d824231fa7adc0e11da13d6618583fe9d631ab47584f578d5a03b424747c790f61f1a7aac1b703c53d4e20785d108753d462e98f4c9e9f06fc00e4f4d8ba219d278dc2771e35393e0478e4e9e9700ec014808f00b53abe3568eae9e9317342e586749d8f131c7634f47825634f27a2c2db06293d0e31d8dcc9e83006421d4f3f89a6045a79ec1bf047d3bc629f8ef09e771cd428f4f398e5a188279bc03100e93cd620786749e6706dc11b4f31814e032a795cf2b00dd3cbe19b83fe839f0b340e74f2d82020c52795c42b02293ca601d80fd00b13c9e00581189e4b10e411f4f23811e00ec0444f2180623c7e0db81dc8f7320643dc47d990d61f6278ec5cf047520ee445883a9e37173c3104f198b9e10ea78bc03b01193c56263872d0a76147a789c2771e23173c7354f0f8076023c0434f0d814e1c7a785c03b0126021a784c3431e0f173c11f4f05814e3c0e26981149e031ab435485229dff10ac2138efd8d5a1aa428c4efb836e007277cc22500b93bde13680889deb0d4408b4ef3836e08fa778c72d0a3d1be637c87050ce93bbe020841a9ddb06dc0f04eeb84963b8e771806a9dd30fac1fd83149dcf10a4772c2cb05920072771ce130bcd3b862c5841a9dbf1e8c30b879c9dbb09dc04447f1908a1fc276dc72d0f313b6676c8de50a4e37b276cc52d0a66377276bc44100e93b56769821d06293b4e118810100b938ee21e8e3a9da3016c02c833b0209218e0b081650629148642288628a3b1484218851c9d9f03a424648018d520f04400473b8d521cea766c6cf0e2d3b2e36086a10e8a18243924ec985fe0bec0c14ec78a7a13ca41cc83908493b161dd84009d87034c0824ec18f7a2176445885c9c5b1a9c7164ebf867e38b275ec5af1d693aee1dd8781080d0d2615f810906913ae615f83489d6f206c44cc89b11313ad6353833d0d6d3ace1858406905b20b403548279116209a758c0ed1d5f116c247482d8f72206441647f991061fe2406c89b10193ab62d28eab83ee1662754c81d07b13a9e2b386749d4b05fc1694e7d8d4e0cf473e4ea38d4e16b435b4ea18c5e18b46fa4e9f8d2617c438a4e9d8772101a74dc3c50c3d3a263498e889d330cd41dd82a908013a5e06384ee8fff050464047ab8f561ffa169c2bd05a53a5635486c90e6d3a4e1628391065a1a5c1744e8b9d1608423f2c8750fc93a4605c84df021233b2747c81f1103220c4404e8d8d261c62176c2c505d93a2e3f2887511093a262f8871682ff1fdc43f417b82f60c2c0bf4e87825231e2673cce7025a341a742c6970e3120863d588209983353c660811f1af1215e43a88569d071a9c3468e7f05fa1ada740c6a70d220ccc35b4e7f8aa216623fbc8910fed200636a873a8f5b1eb440082f68fc7220c3f148519136214273ec68b0d6d21ce43a887299c704e4671466d8cda0c5273dc69b05d539e613483149cef07742be47c9825a047c67b47a98f521f2273ac2c70d521b5433a4e738d4615342c242e7858a0b9a175c2c505d539c61d486c5068f0afc1a34e6f8d921ce2736c5c91cd706dc11c4e6988b611f238fc4cd02290b9616282e48e371c7c32d871a9ccf1ab4072845b09193996353868d149139263538e649c3f0bdc70f881a8aff1a9c72445798d5607ec2ab8596881315e432e857e880b102417d84049ccb0cf434786ba9cc72cc45b5876516dd2cd659a8b790e922dea730c15f1cbf029c08a4e5d8d3215d272dc78307761cea1fcc3f907d20c5272cc85f1caf21ec4144e5586121002727c43f0fd700bc037425d84ba0bdc3f588831009106e205841a8d7b1a9c19e86bc8903393c185873c88f311e432f84809ca7196c33584769ca30b2c0738e0e9c9f1aa4246866b0e6d292619e86ba948b29145248a4f092a2942726c0c708f9392e19f86bc9c930cfc35d4a459486292c24c8a449487127c2558a429c8f1a3435a4e458042090c0358e43852e39063d8888b0fdd38fe043808900b6016407683c30676383a71ec2650c3d20fe435883e9c77172421d4e398b8610ea71bc1bf0ce938d607e80ca8fbb21143ee4e33899e19d2718c25700f538be269843a80d7018c0354e2d8d161ae203dc06500f538ae13180889c53004c006822f00b5389e19d82329c4b0cdc2034879912221e2711c62b0bc9388617b87f51c3f226c4004e1d8442016a70dc01b0026162c20d4e198452016a708c3c70d92384270bc7af0f7722243dd4e1581f60c523e5c8890f951f363e6888b0f79384e43188450f6d1f6e3d9887b0fb5384635485110eea1cea707c6ab03ee0c52706c3c10daa0d72705c457011938260e981d90039381e35486191c0b07fc2cd4e0383ee165a700c54d0ac937fe18c82bd038e0dd41684dfd81ca12322c1c54d0b05) (ReplayFast.packedGroup 6 0xff460a8c190357027c11781b3056e038408183c304be0c52045c2f70c4e36fc60a8c19011606ac2a08dc30c5218bc6de8dc11b36027c1178f9b1f823f0c08181a501f63e4a7e1c09f03523e7c02b4fc1801600ac38f8d051f7b049469b41ab8356386e6cd826d84960f520d5c26d1b82305460c809f035606bc07e810301f60f9c6828f97062a08ac1348dbd024a163469b8203002e1c7a441c24f1f1e3612136c6290c56370c70d8d9a81170bdc3138dbf0f5e1eec419826d0a82370c314862f1b7a37046cd808b0a7a36ec2928c151832220c69b871f00160044055809f045e015c7cd8103034a3e4e18a8269056d220e0a884c50a0e120c6da844f0b16107c01a807884db0bdc6df8fbd0c563704136888319a509b617b8dbf1f7a18ac6e0862f1b8620646dd87af0f7609b469b871f002e173c11c82531f2539362b485870ab109b63e587bb1c9a054403e82531e39022e669809704da115c0454fbd9b7e0bdc7de8d9b182a30647e08d370e3e004400b80ab013e06ac0d7810307ce0c541158269040616346de4fc19b36027c0d580fd024a34127decd9b1b8218a46e18e1b87fa027c0d742f7982a306417b8cd31c36056c69b81251a0a024c07e8f731f7a218c1188dbc9f7b00ec0f981f11dab022421982389c370bdc445c88b19a5220e22b8f0a90531144023808c85ef220c1ea82f7029220a43d787bb1c350bde4418ed511060f5417b8dbb105236fc3d78ef10f9637047de8f929f7f029c0664f939b7630647c94fbd9b8236ec60c82531e3a393469b871f00223b3c6da8fbb889e10627c9c07b00fa00d46da8151089e34dc38f8ecf083139361a18e4d098a01e4001810c9e77163410142f791060bdc76ac7bd0f620f56011806a85ef36fc44188291daa370440c8dc30a7a13e40c28c13182e3cec03d807d000200e401b806b0f6e1fc414c83c9074a0f540d682f701fa1f54682812502a93cee29e84c71b7e220c4148ed51b82114c28f82531e3a353438f80111b6a3b867708dbc9dab131c29e82571daa147c3908ed310d221bc3d887c500d6000403d4e1b80fa094c12b8db51b82173c11c8e1b1b793c56114805c9de31ebc3dd87b710da018c2df82571da601f428088069dab11346da4ed38b7e095c3074e4d8292041c0a88d4d1b7614f426384530a3d38fe7858cd29487011c41148a780be08ae10d822b0629226e2288047010d2246313824f049636146cd81b710f237043148dc31b7a0ff4111888f813e0ae2445cf0b08a236d2444c04108163ec2429c853108a1bb2441cdbf049620a243dc02b1da921d601d8e3e90d700ac769486788a63bc2426c4531e751f2609287c890931a7472644818d521202393c4b91485160e35185828b0b1a8c2c24345857e0d12357c69f0d5d1a8635087268e4b1a84392410d80ce043203ec06500f90b4615e82d085ab0af416a407980ca01e2411c44f1dc120662298f14902b208c40a47e790461f9a3e8c8230fa11e9e44187a68fbf20643ef47c590321f12417c88b105d1f3e42487ce909721d442648459122223a421c8911095203e448880e8fd3226c3f447d391361f4a40bc845102d20de43588a6800f21ec00348079112201a3d2c8890f4920d64448866906722244214425906a1092418c833084920be4188424901320dc2124807905e109217bc80905ed201640382f68f4f201417b40078f4e001a3d2c7a5000d3afe3538ebe9d970ec47654eab8d563aaa756c6ab1d593b3e2318ece9cdf1aa47374ea3867a3a8a741c59f1d0539fe3558e7e9d331e0474c4e5b8d52396a725c6a71c95391e3538e4694931a9c524441f8816107a20bc40b082d1cde35487368e7f1aa439f47398d521ce2233c40d08cd1aee35386ba8d6f1a9c35b46b58d4e1ad239ec6a90e7902c616580b08d731a9c35c42e9858a0ba22ccc6ab0b3138163558e048b371aac2cd45958d5616526ffc6871bfd380e3558e028b2f1aac2cb441d8816107220cc40b0831156620785589c37113c70d4dfd8d5a37f2245c6ad0915124e3568492891b1ab424644918d5a124213cc45704f139962d68e649053366c4148f9319513eb604b8e2b808e114471548299b7e36d46cd8c19182a010404f8fad1a0a007c0928d371f6e3614127846f0ac6104c4148dbd10f608bc714885f00be179408180fb0b7e37041328f0706ae0c547dcc59304053ede04f80411f6b00b470e40ff862a03fc16d80ca9f67113c21d4f1b89963c6a7d8c02d1df53ebe0ae815906293eb604f80411f5703f47d4c02b00b13e9e1ad86749f4b155400e4fa3884e10c4277426784ce0c52436c84510d93e86391860e9def115c77b4f9f87ee3e5a7cec6cf04793e5e01e8f969f370f9c13582b69f2702747c94f9981323e4a7cbc03f06293e5672c85e49f2710fc7c8c02900dd3e3e0db887880c308bc02fc05f0012018243cc5cf1007099411c465785ee195c43c880283cf089c18a41df83ce00340ef4279808a09e40444f8d82d60c5278dc4c90ce938367068f1a9f1708c418a4f5d9f1604dc7ae4f8b992204ac691480b85ee208c4054f899f1204bc09d8d229f1335b40908d409e7b174479e4f87862a0114137808c9f0b16ec2dc85510b353e0e35887a29f0300b411481e69a4334846468c7d024632aa690cd21023e04e469c4d219ac204b469047b19116)) (q (ReplayFast.packedGroup 6 0xb9c0e4870d000a404c27a4fc5995236f481e821d046234148288faf982a30647e2904f1a6e3ebc38f4fc59952305460c904f1a6e1334055831506ae3f1408b504b837e156281ed03d0056412a81ecfdb1b7a01846cd8ca9209a3614682805d207a414609f8db8a0431a44810503d801e002c65482431c36008c03587af0f7636d48278d37099a1c7c0a4815f1b76112471d807d089e40f2827c12519514136016904b9fb60172030c09f00c13fd60168ff4a0930cd4119504784be08e2822c44902a201f2821c0a7019641060e8801ca07f032c34e80cc86bb1b3c1ae503d84ae37020b3c16708aa3c2a13cc09308ae09e44318f0aa077024c01d8edd88ae3b7281cc54109e5171e2e390378b8a19d2813c43d204d40d606580cd20671a741735031837e15ea817c1dd03c215cc174502d802e028c0ee82cd0175073e2348411039e033a815c7b9107140a678d86750b8e10ea813c5fb0bfe1c1c32850258b2e19bc246502389ae0d6c08c4fc78b86113c31a8fc6a027131c2668dbb1a6e1124809502186661ae280fc01703c103562e18fb2819f035400580cea03b172411c501b89aa19d280cc2771cd9405e21e85f71eff1c3437d8f1b1efe19d280ac15b1cbd404e0a880789faf11047eb5011845e190c159500f8456015a806c7010ce9402e21e90098e0e17da803c3c10daa1cfa753c56d1d4d40162a88596a007215c402500184a60a5a021c08700860c527ffc45b09193ff62e186350bf538560818e149ff7085c13e4ff98c8615bc2fd4ff7877a3dba7fac22900ad222e012888a9fe71cb428c4ff1804e158c7ec408b81163e646544fef8dae0d727f6c3151fd7039c075801c9fd31eec03c4fe78d3211fa7f2c6e10c5e17aa7f1c09d10f200340364fe1805202640364fdd802201627ebc029013201c2717c4531c5d3f46020801c9f87109c0374f67913636d271fc03100d9386e71f8e1a9ec33e5c02b4e3f811602646544e1b8116220c654488b8bca39647e04883805201b22ebc64704460ae2045c08b1b72175c441888b1b82386c6698db5008e3d8270dc4491fa236ea445c447089636ec0b38cd29107175c222808b1b72386c71f45d79b7e022c6dc8fe11106222c09f8d050bae305460c812d005603f469b815d02b2029c6de806b0042361411480ff007e0172445cfe10bae3f0c4454e4d813e3f72448c09f045e0ae2445ccd302b63f5c69b45d79fc236fc0458db91116224460a8c190bae04fc682802b01fa04b469b8e5f014e10e426a84d7019a032c34e86751b7a01ac0108d851c1b06e472645d79b7e022c6dc888b182a30643da883f1c1a108c2eb812d027e3d9c69b8d051b76397c053843509aa135c0898357005603f406680cb08d21a7427286750a4a14a40df81ad1b8600741fd8f969c1b1ebc0458e0d1b713f864458dbf1b8218ac6cd8dbd011636e409f8d051fbf027c1178fdd81fa017a7edc0411b693f6623584129827027c11782b69117304c669808b1b72222c0ad8fce9faf022c0968db89fab00ec7e9c0931f55222e4458c13811636e460984491b76386c7e8c15f1f9f04b469b4e1b88923d9c6dd4c139b7e386c4418c131f860f527e6c1b500393f2e2de82531cd53f0e0a487af0f7601e401a8db51ec3208c6de4c139b7e386c4418c1307a9305e40a88a29107092c4418d9a9827022c6dc87b5107e04b409f8f671a6e34146dd80a71cbe12fc08984350dae13541ab8c13182e149470fc46b09c9305e60a8c191f8612fc6e1852909ca00ac07e84690199304e6df87b71ec2366c125808b1b7204fc682812d1a6e397c21c80a702261b5c26a87af0f761fc40c28c151826305c60c86e11c3e094c01580fd019a032c34e8675037e08e27e1c02b01fa06b406680cb07f61a747cb8f4f0ce9219e26988669c3f01f403d8297053200e401b83a50642387c1ee4fc188e2104a7b0c7b31cae1edc2908e1b011636e46df806311063d842de82651cd6361401085630bd6138c2094f9f8e5a1e7a7c9c0fb04553d863db85210f72179c3708dc3107212f425f88671b75386e0458db91b7e018c6e085bf1c3605247b08d9b0496095c03e87bd10ba20bc26d85e69ec3305460c812d027e34dc682815d02b2027c07e88a681ff00cc07f4ee18082016a70dcdbf1b8216fc0458db900c6304c60b8e1b1b36092c12b8ee100d6000403d8f670f7a36ec778c4bf105d3b8612b824b0b7e1edc3d78ef10a421fc443687bb0bce0a5c14c8ed30c1a01ec03e86e10dba07b41d283210d4200dc3d3889e9c37022c6dc8c15183204b409f8d371a0a029c04f80fd005606a406680cb07ce0fdc34e8fc304420b9a706c0631ece36ec25f880685ef00b4110805683570f9c7cf408b8116111417b81ab19a6059c6dd84471b8236d402380931db90bde0d58cd30116111478541ab811611142258dc11b6a0104770408b9b7e0bdc0d585411b8618bc6cd8dbd011606640ce8060835736fc7068e1b01160bdc7c9808b05ee189c6df8c15183237043148dc31b7a0ff40d54e0d81160bdc3138dbf182a1ebc3dd8fc11b823f2c669845702b638347b04fcb8292189c6de807d04a636d42e78fc9889e3f1e2c5861e9f27189c04f8f93032e01846de4f93813e305460c81b301c203f40818d051f8a08ac7c94fc582ba3ef27e0c6270c5218ac6e18d9b1b7a) (ReplayFast.packedGroup 6 0x43ac01590f3036e43d400e8889019600f416290eea1eb004416580a51dd2123420f8c28a1e7434481a50ef98523ba279ec439085601d4006823c968306b45228b4109ce133426583f521820fac1fd843908621e6430f86a91e7a43bc11e50f18066032a875c4f1099211f279ecb410f321aa426684cb07ea430426484c708723cf424983071e3606fc11e4f3d8992131c218848d01de106a5a0c43908621df43c9861a948b06b41fd84e7099a132c1fa90c10d562d045228f3d1e361aec2c58c1e9e7b1aac5a08a450b0e1aea5a5c4cd1a8a05c45a2c1271a212d067838f3d05923c6a522c6190c2a1e62273c1ad087210c427387030f121ddc3c6861b21d61c9e52287271682128424d8b4a96832d142568b608e4f12cc39384a7168143be21a80170026003407886cca1db3e5c02e50eb8d561324263848d060e3c6c2c8848a9fd33fa43d750e9849618ac2f350e7847a08e41de8271062913de020841889e313c421584f6a1cb03ac07080589c4f016402d81f31c4d32a60148ca8a1c71c8c28450e189a6057c28d50df9f2e016a86ec5c90479436e07e802b07ce0fc41fb90351f2e029480750d988821faa86bc10105b2032a807c09f201d01e63db87c300d6000403c50d5885a10ac869c3510232434600b823c9f8700a47e18f22a19f029c866c351023132a62208ca8a19707740f085a91d01180632d86b88bf317e421686008b2f07fc2cb4e5b8d92143472d50c98a1a396c3358dfc8d9b007477281f906291b2e36586cd0875431e0ca8083030143161d88724904701044114a498f421e7c3458a48a1871b1c75c50c1876a3dba85fc68309c61bb285ec04708a2022285dc6c10e4942e63b983c50c2e39ba85bc6970d9e3dbc17d83bd1cda0b9a85ac749074e0f72859c65b0cbe1434246830b0e7542c6309873ca15f0e941ee50ad8cb2199c23e50ab8b8617f2854c6c90e75429e263845308754296010824f00d5428e23385c6a143201c42d85e6a10f1f943fd5075a0ea397a81bc4390bf5408e21c84ee9fe71abc74783da9c2714ec6dcc4531fe510962128db5907e13926cdc6a70b65357e30085fb0d9640da69bc7070a8213cc21c85f68fbf1f7c4324d059c2601aa60cc4c3105d305600f806a82e3306460a8d9b1abe05c40148db5081601048438427085610fc6dc81350246341469b8e5f014e408c00e8119037606fc11a83571e461064076831503020404242909fa07e19d284ec1890531426e3dd87eca133102c2aa8551003a107420d844d1d9d3be60808ef8a12f163c18a5095889a106a849c01100b942462698180a11f026c71f508d8b861882404c2450b7e41c42908808a117009c2b18412a11300bc03a508782e200a403a8170a10b095c03e50838452078a43ac4510082106c43a8418a10300a46544e31889638c283fc31f0d5d41f63f18210a0f713cc27786950d9619d283cc6d507830f0439c5077899a060483ac3bf0231419e42286ea9eb7012c2cb84169b0b023c43a4cd39eb60162654c09b00e105c66cd8d5f182a30646548d8519a600ec6da840b08a2419c015811f027234dc6dc80a7003a1c7c0b8816b02de106420d848d03f611cc18a907382020332838c5631c4541be21e85faa0db05dc78b506b81da1242711c5bf1c453e2e10e8f8aa0d302541319010a0cf34146cd8d5f026232a2832c4c71c75418e2238806a0c30f5c6e14267810e099c044505f86620ba282ec41112b9416e23985c69eeb09bc7ba417582ea05dc18a42678786099a70ec02d0076025470e4a7b850e29ea82cc0a70231415e0549055890a119a829c1d500393e360b78f8ca0a311442058e3a9b0b32a46cd8d5f1b0a04e46dc504f80b2017411780a0a09b04047cb503d8026078a7edc7ad0fc208427e7c6210b3a18927dec01d1b7f133405381190e3e0efc7e2840b1b7d36166da80411952366c6af81311a0a01dc6c2811f1a6e1334053871f1f8a04641df8db5081600ac60a8c19003a36fe71d9023037e113433a818108e636f6243846681ab102c06a4d859b6a102c6cd8d5f195201dc60a8c191b7e008c6de8005006a047c0988d371a0a1334053802b1cbe046400e83bf1f7a3614127856300d61edc3d987dd1cae073420982cd08d2034a7decdc1036a040481e4dc1805a016402e8221014136f60118d9b1abe3f6c682811f1f7a34dc0538dbd0082208c6e0844b00f21ef43d8806b049e3f3a81ec0f90629404e02583149fb7366c0988d5e9f9f22246c24fc5887a1c3423a84f49f7b366c6af814902963c3469b4e2f8b9e38ba7d7c239047a07cc1de827c9b373f846cd4f6788823cda70dc441013a01ca6cdcd9b01fa341465490511b3603f468281031b7a386c10e8fae9c3736d46cd80fd1a0a386c6de8ca9182a30647de8041087a13347b3871f033205740af84ef1c2a399c2c7841c9ecf133421e80fd001602bc02d81a309de13cc386847c9b77090c0354d9b9b7a305460c8d9b19a6024c02f8231043a218c7b34d9b9fb632a46de903d045208c47e2802b1b3636e481a80a71f9d366e7e2802b1952386c6de80611b36008c81e82291b0a090c03587af0f761edc3ee8231040a305460c843d1b6a102c809847508e60b9c2e380cb014e029469b8dbb083210ec263848c9b77113c2268dc11b76095c82250139c3610f46c280cf059a))) (q (q (ReplayFast.packedGroup 6 0x3a6c30d518b805a462a0d7c15d07ce06ba8ecc02d00b1475e2a885a11c05403e05381191cbe0efc01580fd225a403a894c0332251073616082bd004207328eac7871d7d41c61229070a3a7133427a4f93a3a601647c9805aa3a700fc01e88a79c2a229a781c15f1e0547461a58261046d473e2e4834b0475473607e82f6a397395c8e4c46f2115471e0168229036e47162b781e0a387095c72251c18b3616d28aec33f0d713f0e01d802900de3f0c213915d1e1d46fe00d8238a37b113421d51bb8052026c0364f23a2ba3c8a8dcc115236f10c404351b5817a0072837c0e9083d3f362e4906e9e8b3f347a24f35881a3cd27f7c5110e7539862698e60822304447f75063897e418a8c9c03b012a3bda311c3ad0d8e0d1c60b87248c3b188c219861c82ff464c0bf907ea367029c0894fcd8816012c7e651b181ca04128d7c73d10020eec1cc51ad8d8a1bb2690c1250252330a63ccc791a4146ae34e80c720bd46a60f786070b05469e1be85e10dd5469633d91a386521aba8d0c383038e0b428cfc0ed03054676190867f0eca3fca8cdc6790d5d46660f5820aa32f1a1416951958b5e1af28c9c67f05a14646196918f8d2e0b9a8c6c789067238b28c5c22103c1462644c90baa30f1b1475c5185878a1cf28c1c7490d821a828c0c3bd0c4145fe0b18169201d45f640d88990e4945ee3769179908a21fa883c023220d1f6e3ed81cca2ef14f40d6517589ea156c2348412a2e71c2c27951718d8e1a828b7c32f0d36075c17551698d2245a28b6c3b9080545ae19982e8a2d30ccc35d516786661a4417351658e2617f2418ce571061458e205840d21e9458645e801ca2bf1dc47164ec586721df47624f2b82b63cac0378011084e021a8aec3c300b2016c8728cd3020207cc18a515b8d1e15fa8acc1ff04f9455e39881690a3d45563e28846a13701f484d82988edb0f44372876ca2a700b416b822503b9454614b83210531453e0108dbaa29b1334866514b8e2219d277ac4cd1de945262678518a28f0d440895145808e00728a1c2d7044e07728a0d09b052d3d2633a8f49081e429a89fc43f211144f621b8624a2770cc41724ef9805a3be289cc42d047944de21b801ca26b029c72f84d50e3e44ce81f8477019944c60168eeca25f08dc00b8118a25b02ac0ac8114a2570cbc172512985ba0772893c217036a0772892c0a501f20342447c221111d448e2e4910ea24315cc2b58674a23f0fd41f88650a06f10ac81b511d83da39ca88dc35104753d0626b83551e81445e88b9119877a08f288bc22b04f944562e1843d214e3dec21d511383c2077c0dc82df0ce944462208072a21f06dc1a8823c8bdb10f421c85ed09e94436125806a9fb3395c7ec510b81da1232884c56f0bf1441e127882d2115404e38485f8948b005c0558a45030101260249012a20b038428d5103802e00340685101836e079287fd08705a943f61518238a1f70ee40be82ff08053ece2058fb2a1f3011c2288418a1ef0cdc20150f581ca123a84ac84310fd3d067a081189f63002481e4f83802e078a50dca090822286a705c5111b0f0f1c39e4aad855a02842a58aa3887e01d21c0c48f212a1232062c69f065603643d340bf818a02fc00e437b836a10d4016803f00390dae1bd838106de2bda1b2caa306ca0dac5524aa395460ddc5564ca781d6329a558c7031f052aae6c38ab915560d845584d879b0e2ab41b68aa49b0f0d9c1bc8aa28117022c38587030996133421c84311c16004c5a586ad1b0d382e87a82389b0f1aac875841f0c7630a26bec3f507392d160638b44811713c46c3843901160fd43ce8edf0d5235f45a582389afb1a741ce408b9b0e13342658d7d01163ec41f584f11c163c7413880fd215a3852071c0e301be007287ac2751ede08f27d8cedf1e39382e16484391c15361e04580fd1b0d3d3e13882750629367638584f09b0f361c2648d9d0e1611f42784d9d9b0e022c19f86bb0c761a9c5a584cd087210c46ce859f0c36353411e4d9d969610e46ce8f1b1c170b1c11e4d9d8b0e412a6c3c7030d1e13c26c1c4351f6135f66a690c10f39327e2b38f1a993b03a400e4b4b859206fc78d408b9696022a5b0c591083d2d2e13b84c9099a10e421882390476004c16481bf0112382c0cd8fef0e160e74278869d1e3639d4353879c968b1a741754a4f84a2093c6be40eb81d636741268d8281d7091c1218d868193090464f408b8192022c26684c7087203ac7f7823d04760b240df827503060c4c0768a4e81d71334263843507ea1c2c1ce839909e20b1434e83bf03060c4c07580e71e9e3c6a064c4c7099a022c7648439001a08f47f783f50e160e7427880c90d3a00b41754a51993a158c6634a4f9e361c0c278868f0949292e381869909e129161e183bf1e0d139e36090bb0dda211444e44a5894a139c52584b5149d139e25d84b716c1129624e84a3094a2942045c1ad07ea139c2788a4508ea1a6487a8b4b0c7613346a28b4501152d2e27384f1148a1a3c0d684cd09960fd486087991696186478e4b4b89ce13c452286990d1e11d40d683f50b622d2a87ac439085618dc2fb50f38c6e42aa83fc67f20fd21c64408870a1df203444650eb887210c45a0c6ab0d52186a522c4e7035a133426583f521820fec26484c7087210d42188a45168218ec3c0862504e2) (ReplayFast.packedGroup 6 0x45a2f6c43d0bf217b42ff4cf39ac2050c09f8cf29ac3358409e8cf6a18f116c23b422d87ee08b415c4bb588d611bc5da4f7381fa3dca861c7130bf142de2e485faa0871aac20f5029887a40a20e6c427039940c62628806a037130c25f8d429fef1724131823a9aaf1724131911a9a6f0b14163839a9a3f0b2c16381189747039c07090f08fb7355c0968d1e800f001c3ed8ba2980713348674bff844a015a5eac69908f92ea626b901a8fb72ea42ad8d3718061f6c5f8856f18792ea669b8023206242dc21e90c3175205c4123806b0f6e205c5ea8f7d027a2eb25ead043048e0afc15e86db0e0e0e2409583d117a92eee11e8ff704712ea65ff8ba902562eea5d4c107099a04f45d450c3a06205c409b8bdca16f40c40b88143185940c68259031185a04b45e1909982b641a62e491e4a06340c4825c43d23d9410e2e485fea0634774616500f88563fee21c85fe97532eec80a8ba89ff300cc16e91009f83003c00d81dc9f7b0b5c0ef4fa1814e046a7c9c427086617fa795c69b05cd3b4e32d86690af5010e43180429d9f15242794ea38d5a03b418a4d9b8d56366a706c5c9047a229c8184dbb887a1c4c7634d85888e3e8269bc007174641a461e4c6581c2041262ec6db0bf1315e16e81de9893027c7c94c2b8cca4262613c0291b0930960199042981b3a548d74c098d02469a522c29323390dae522817a86cb0dac1b24c01887a34da5fec62b1da505fe18f817e97f71a048d04bef8a7e455a5f6c7572335293e1258a4e97d700ac86b408b8a82022a5f2c3c3218d2f6e0128fc097a300ac8924bcb805a449a5e0c0911e552ee61d39182976f02740364b8d875a45c25b0c44f16c12e2e2a08d9c970f0e3c85b4b85875a430a433c15f10cd2e0e21f8f36968b0e448c848a78b923d923e6c5d120951e961988b448b97039475742c38b963832160c6ad1d9d0aee3468ea2839b10cc2fe4007839a172403b82bb0f4a001c160843d0e2617f42ff855b181a1f6c16180410f9a229c7368f65111215cc2b58353069609f418891211e36117c27a48a7800e0b040e685c90e2610f42ff855b0f4a30343ed8bfc8f9b10f42e482bb089e3ecc26484cb17fa39b489086150d5a107a161c007184d0b0662b80078f4a07342e482c3057e471c8ff843d0e2617f42ff86350ab6167462480070582010420d844d1806095c3ed8bfb02a2131482287cd02191f6e01191e88583008c16082bd18022fbc12187db1b75001e01187a5039a17248ff843d0e2617f42ff8635189216742d5856d0ace2e0c0038035170a229c20d841d005610c4226805d1cce13d25c2c2bb170e2f0478d90d29707073415d8b8518022eec78d90cf114d1e960e685c90f4a2e0c21e87130bfa191431c8c4917162f0c08f8c6517d6027c1f88ec7073a31748d78e810e4628d65198a070eb628d25c5c35122360a941cc4b838f4a315a5c0c25f04c238523d2c1cd0b92190c3d287bf887a45923d2c1cd0c8608bc43d87bf17ca309408f87a490f7027c1f882b88f4b010420587bf171608bc0e685c91796229c1a8911b005621ac05391b304c2017407086cc839b30245c191f700ee0aec0e687a5178639b42e48f65077a10f42668ff901aa3fea3d2c1cd036e39b401685c918122e0c0b891f70046019403b82c305760b045e08b8718021334123806b0f5e1e9409b803517b6403c0f281e1225a0cbc10b8f4f222d07360e68b8302e2008c03282c3058204dc5f6806b0f5e1e9401a8c2723ee2f445c6887b17d507368e385c9181210f45c1817123ee008c032807705860b0415e813717da01ac3db87af0fba205c3d28035039a229c015886b170203f402e9035040a029c0e48bb89703102c15d8b81176e029c7de41cd97da0afc15e8c0117de07342ad85fb0bfe190436d8c2b07a20e225f6c247049a2fb2604cb8302e247dc3df802300ca0b0c1608b8b17963024123806b0f5e1e9409b803517ca309443dc40b00ee0aec43d88a69ff322240db802d1ff2029c180902ea01f17247b281b705762f045c3835b22421034057801c97072e0c61e4c578f7e315a7fcc02d0b9222240db8f65015e07841ad91209b7f08bc321802d0ade07842fc87070026017475f85ba970747fc21e864302e247dc03b82bb0b9217ec7fc85fd0ab6159c2b686fb23ce2ee45f78b830cea229c05780410056102c266801d201e36fa8f3c023049a479c03551ff8f7e30b28fec0e1030147de0958170a3eb11342059064a3e713342794b8983321c7a453cbad23ea300c8f987bf185a2e2415d84cd23ee097c130813117ba44b404f88a6a3ef172488d91f8a3eb1efc616840b23ea1114226844f186a31248fb82570f7a01f48228149178647ee77a91f9827a05c28fac7bf23ea30b28fbc0230f6204f46dd812502e22fc48918bc2a3eb38ec26691f3824a2f0a8f8c3d7053147be1db827ca3a71c4c8e951ed8b921c4c2ff51eb8c5618328f4cdbb0486479e3db87dd0399478e2e485fc800f019416182c1000d1efe8f187bea3cb0d448688112a3c701dc15d812d17122f0c60e840b008221ec8eec13917b921ee0158e6101fa44d402e815d02b200ac053801d03e221ec8ee81808f7f04fc5d64007800e1efc71851e188d2476a8efc69b0ae9477601580a71f5603f404f805d01960cbc8218232a3b700ac07e8fbe9d37)) (q (ReplayFast.packedGroup 6 0x373c44d815b24a508660b58025049600ec011910d0f6e1ecc2908e570432104c711846f1fa6483c688882322c90866011910d0f5e024c0b3856302de363c6c48f3d1136056c91d416f8126059c01d802d243e476492e80fb188630fc4318dcc82d70094011803b02d605bc7898219188a311c6c9914f0f5e1ecc4198e5708264984234846f1b9e37bc6fa8d1308a2106c20c886b0b1e490441491e71ee90866011824b221a1edc3d985211cae388c209846f043234549078a431a210866011910d0f66395c10c8023082611ac09b811f02e249345218ddf18063512926cd3d1806372279ecd911046362210cc023221a1ecc72b841308d6092c3db85211c4600ec9268dd1043231346f18451083621ac2c7909724e13c4e6b99263249d05be0b79261004a05ac789816f1e7a499e0988d129e7b05bc012816b1b263c4c8a78df50f5e20cc6f78c47188a00ec4358dcf08a2106c20c858f090649044148f75091237a4297844702723cf46f090971a8d49062418c47188a03b47c6906d1a8e37a429784471e7905be012816b1e26158c0b79001826233fa0b7c02502d600ac011910d0f6e1fc429087af2486158c125803b10d636242288a43083610646ca858f0c5605bc07c80ed00ba20a4102900082df11445fb8bf300763dd48368f79105249040b7923a9e2735cc2b18d5482d70094011802d1e26499c125926b249e44343db87b30a42395c7118413189631346e8846908d645946f1816b24e3047c6a4524f8496008c927526f845200b444480bd00b949ae9358d710452156c898526b8ab600949358ff924db04dc0b8526b804a156c016926502623442933c025004635cc933926b00d604c409c8247023e344c6f081711806351a935cc47188a00b401187b31cae104c234846f08d6373c6898de102d649a608f8d46a4cf00b42ad8def24cb08a477652639ae2208c6b352619b9e290c6f7525f885a443a92ec03b012621d213cc03b0126487c13c525b88d248542f45259828605c292bd0971a5d35862668d60a4ab34440928d44a4a7344c928c1251a8d493e6ba8e2310ca1ee4886524d97e641c4625523b9b2a48ec695524b8c5637c2924c40f03720072923c53107ae064a922c2c501a1490e2b18d90a3e318bc8f852419bd641c46c7523f97e62fdc7c54e439c86443230cc6190a3148f62e98238a3730cb418a4e198b4a193243ac02d1c31009601288750122220a43ac025197246e465d887518fe056c65784511e1521d62df8b99195e00ec0b380931fa6114443a8cb518e6472491c8824a37332bc5218cb6978346e45e0523b8b7e48e62239030a46f02a423b52358a7a131c4265233a21e0d4421c8116a463185c30c85b2a3730024005809102b646e2917c48f0a4548b670a8f8b00ad48ae35686a90a3948a6228841b1136163c0b281611ec73e2c70a805e9dd314fc3968ee91ec5489e42585649cdf1ddc737522582b61c7a911d1ab05d21a5c27848638816114485e889b02ca218c36681ff24430b0420f51d98076024c8ec521f805a040c5ff521d876e100290dc66701613ca601680931e5148667938d2ea42f0f446bb52158db613c2909cf271a8d484634c8476a41f11bc684520d85ba44a4878c01721e11f7e12486e90fbd482e1dd873ca41346440b84f498dee1c0c7a452078b26107a902cf750471480e2df85e6821b1ccc36c40a3802e028c08651a78202469a900c5210bd547fe1bc817ea3db02ac00e51e9858a0b240f1443f8052023c21f8070a3cf00ac07c80a50199479608082d9019d4776112821706290e261e886e3071129fe146828314fd46be0708314a34f0b6c8784f6984923da28c8c1b72251435e00e80a51ee9043e07c80a501e1039e073810ea12f3e347864f7990d6425c20d4f5f805a08947af4f4585ba033a0bbc17704f709ec414416b9e1a029c069816b02de3d12784c45121ad00960128ee58d561ab401d841d1845309e1248f78843336448388df0804b309c0128c1f0431309e0128cae821b3c2408640258076102c2288025184e00a4772402588a200ec20d8419004a20ac2908cb919422e6465b8a430b1e32ec8388c99005a08a48c881b700ba1224836833103b900960128b99007600a4850cee51f87102c60f47df8b7e18ac8504025804a32bc10cc08f1f85079e10c81e68397009c2b190710fbe072a7afc2db03b93cf60a684c50a0d3c9e1a890d51e7a3c9c03a4f17814e43c2787c4cd022d00967878451008e106c2c78419184e32e478b848920da08c44358c73239211bc0128c99082600b40db855b1ebe0172836c3151eea41b278bca4308a2309c65d85bf194218ac023841b0b1e16048c88cb51932111c838885b106a18341298f17206231fc7c6886b239231ca818c06720613e862698fa0a34339ac2168f36a33b15c433a519b8ac609142f25191808e1144791c41905822222787cf0f08a23732787cc27196d043e1df810f02f9309e01d808f00523c8c7874875808e106c20c8875184e00b464c51838c1a20d442d5171899a41628b2c46f1a29349609b813d19e9338e01d802d1dc91f263e48ce3026204fc6924ce38f92338c676505383b6414a80fc00b203d455e16282c903c9449e09b81431ad944961f8839ca22f10ac21c85fc84cf025c023889b02c2099a86bc6ab0d5a011c20f4d6182b6) (q (ReplayFast.packedGroup 6 0x4b5634d86748a5737942958deca5a704cc6394c9f8ada327a967c03304460b7496752d1886213d2967c0d3002e44a2911c33124454b3622a906484170ca4105506d899a41b2965c5c725294b261678b06a58f039424852c58a922daa5c8c6650af52e3e5c88b8f06294b0e131901ca58300b490452bf88d631d295ed13b00bd32b6656812119294aee2fe85f90b8a15ea95cc1251a711f6e09c87da99cf339c095814319d94ade795918f0bf149e673d8394a297446c81a4ed58c8a49e2715c50f0919025604a8ed51c56373237fc6ff22953b561318ed4a5131a9c35586590cca4a2276ac095007638a476a45378a6e377295ac1391a1919b6331866ca5670cdc08252b188e602a406652a18b9239ac0db92a0a53f3974337847c9b8f424408c4215843e085418a4d659aca04dc0a18d7a9acb359409c8dc6a187435494f85fa90f70fc4389839d218645bc43d52af861e0bf408252ad815e0462897c6cd03fa0c52836c351225d3d3683680608e2313341a8839902321bfc3888017015e3d3411e529f8b924a7a955cf9d17754aa6117864310f54a9e0a68ccaa54b10e427a52a3854208e20d5c0fd0356436a950c43d03c20a8485b529f86a217f43878e0c9a5335ec0968d28a13f06fc070909ea53b09848e7529b81f23d8294cd03709aa3a9a94bc6f50ce94a56389843d0bfd4a4e3338476a52317243df50e3889613140a890e28bdb1c4c2f6504d8056016c826805ea51f408435c868d03c54a361dd8620a5170efc0c051938dee1e7a692cd2502e109a61349192a48b0b2c92252878cc21ae2942c6ab0d4e16e293cc3f30571482616282c903b948061f985d6855f09841f082ae9c7b173c71e51b98292094c03e519384d60c527e9c26305653ed671686b90d1e13d27cdc2c523713dce1328f0699cb191c6724f3ba19e10e488d4ea984c620a270ec3f3204133961f982b0856f0adc04b8fb5217a373415b80971f6a00ec042815b1fa6387403180611d523cec7cd819709b2304c7b986270b7e418c42d85e5027e158c0968ce4a12f0b1c164823ea057050c0958d40a04b05848124fb78db60e527dac263056d3dce15b9193012e08bc7b991649f373eb40b38dca9e770adc04b803b1f5a08bc7b9805b001634246e48125244a34f2754c2b7049e3eb46c44e7987e20aba682c3090b3522462df902a906f1fdc75446499a0a17aa15bc649013e37340208fab056e113c2058d11027e495c0928ddf1a8a133486a8f188c930adc31e809f10460184714822f1f3603ec0818c1f18460c547cb8e791e750ade32482b70ede4a046e842b78c920adc3b7cfb71b990ade32482b7106e18a401192790b7e19243b7855b0bca217c72b841325023f7c9074837a502374a3b7d2750c911dae90087b68c9349e415b85d50ed61924204924315b237c43148df28ed73ed404f876b045e01847148fdf24c20fc48e89097055d1dae2b19279056e17542df92850bca216c42f8e57250e112c44881710ed604f47ef8d168ed705c493c85bf0ac6179442f8e572116218441b86e3027a01847ef810324120b9425784a90ed61dbc39183771a1e14f45544891906a0fc4448822f00c238a415791d104a6097c3068e150b02196433286a7251315f42db5287a3923f7c66452858c4e18a41178fdf10f649ee8fc8d169f6b027c1178fdf19fe04f40b883f11f6949e6128824f24f249ec7c78d90a4f705c41f8863d04ca304a93cc25124f205c282fc69b20bd49e61f8824f056e175493c927b036e47441119281005a07741628c2318914a0e1608418a503088c04f927f805a3b8293ec041083949ee12783f1013e08bc7dacfb5055d49e6324888f1b2149de1c7823c8f9b16243e65275844244c2939c0490912107a935c25f055d473604f91cc835706ac17b45e38b7e18a42f1526182e2497609e8d14a4af05c409e8d10a49f332c0928cc8a483005c00680d29f6b2fdc5f98f9584be09845c0ce1500c1224616282c7072503fe05380fe8c7f156c77642b791220adc127809f1b9a01047da8d90856f224415b863f0c4e027c5c080fd1b9a01047da92431b2237c468885bf1f2a47225c0c09f0baa017c11089d78812490c4eb42b7a48203f492783fd248203f407d809f247230fc68882b7045604940d78d44856f30fc1fe9239013e2e0415b52419b9a027c0208fab2482493e2a0924d9a2204fc6ef5241813e0ff40d9523b9122336a91cc6a70d521e8279fc15f06a23cfa682c0231a0939e67cd8e7891230ff43238890a413422c23591d9a39234328b2cde3027e345284bcc4b189a41b612f8e1489b7018c41588250a42201c26d85e8a05b2ea408d4f298ab6104a78bc0fd03653c4e70a8f609df3218c34985ba948715c434b81de90c716ec2dc85510af905ae16e8f16804b05ac0128da882df002c816402582d60094011816f1afe093c4318d01105a4722431c02502d605bc6bf824f0076008c7e98da71ab621ac03587b31cae218c845416f82d600945218d0102de04c46ad4a4382d63ca4016803b004a3be46d3822900ba03e452182512411290e0b58da71b3e290c6d585bf08a2106c2c78d5b180e3014012802300d61ebc7898da5027248e492b8da29e2711446038c0520d9218e6d38d9f08a2106c2c78c07180a11ac6d190970433047c697416b804a08640b580931faa) (ReplayFast.packedGroup 6 0x49c3ff50c1827a339a7e9c2e90cbe02c26e3c7431b852f9e6e381128cdb07ec336407f876a01fc89d833105ce19647cd865b037643045f383ff032e397c21a8439236a07f411c4be7876a0cc403f82e70cb23e6c0dd825f22760b147cb91b5086e08e238ec4e309c225aa336c20123690dee27184e1141101fe19883b506f60ffc0db807f0cda097c91e407f86620ed41bd83ff036e4d8c9b490f726d6075c8de871d0f2e2f9c0c082631fa639ac03f843723692f9e1da837b21ee46f438e833107fe14ec8478be6a37b0cc41da837b07fe06dc9b182e3058a3cd47cb91b48e3b0ed41bd833107fe4da435486a7036e4dac86090f70e3a191496185c90ade1e640c085f5237a30a238ed1ab076a0dec19883ff26d204449b686a90d4e06dc9b182e321ee1c743cc82a5012a39ac0c084331df94db67d190231dfa39ac1318180a6d749d41ff5369a6d60cc41da837b07fe06dc12f9363247a4da4860536b86620ed41bd8f9b0cda196486082e91e1a397c2158f3717cf2f9c5c98b9d02762e5a5f3d36b183604dc5f3536b8272050c5ec53699cbe10d421c91b503fa39aa1bdc0fd06f54d9e05e80c3235646d48b088b922c6125445d53659426137c510437b876a0cc4174865b0cb2430434d81b7058a0dec00c92f486f7065c19882e9076a19647cd865b21820dec08a536386620ba434d918aa6c3414c79551b5818646d29abc1f526ad4d7e0f9808326494c5e07e9316a6bb010420c848902e63de29adc14f1ffd4d661328f1c970f1b3c5c38716a6af07c400e53558cf61aba368c6d10e6d4d4e3208566a6a307cc13e534f8d3a079271cc4571c71408e21690228cff19fc83f9067a0ce21fa94bc5c90475159e2b385c70e0215b42fc45678bf617f42b68567252d4d3632d86690af9299653a8a650c1229da9a5c66f0cba11da9a4c0e1268f14440be53458b4e3aaa9a1c60511414d063018e04882b0b0400e841501de124299fc60911431c94319887311413c2e0ad8f0aa67b005c08d533b8d8a1bac98fd0ef1d711bce334866b09260c3c2cd46ef8dde19543794af7858a0cbc18a437187060dc457b4ea5834e0ffa566c0c11cf52b2633f8ea520fd298e1ed8e8f20fd296e52d8ac914ba140c56b4a5b959a296c27d8a62959b13f427f8acc95f30d8c1be837515f12cd659d8b35263e2ce27c8c08f1f214ce6020805ca66f04e40988d0696771c8459d531d8e9e4c7281cc43d2071099e784826697fb112c5fe41b98ad606e283ac0a720e9420e0169082a48b00ac9225057899e415a91ac645202547a60b49234821f00f40874bed86522fb25f2c0e117c9143e076850e839f009c0e75113a3d2444a556c1a7155941ee21c907aa66b1b4421d52d78c2614628dbc0a720ea3bea80ac03b0126056c8db90149f43112403288069ef301047bc417382e60d5c7d050e9808221d22e2c0291dad16462b392d6837306e42c885c49fb3009c83885631fb2217a842c5bf21d13fc63d98e571fe13ffe22590848a1f143c7ff5333948e12ec5aa4fdd80163f72998c0fd03514cbe81080caa65b185c1e28738949f002c008805a81d7293c075532b8026003402d5329897e112403288089b33090c1258d98a64f090c6c852bf88de4afa991d31f166a4c8698f932296772cec59a931f26412cee3a587530e8a2cea992c3c304f94c8e3af8b7ea63f1d943a7931ea6431d2c3a18b36a63f1d6c5be531d8e861d345974673860e19cc246531b853a0cd490e5319956a2b7c3a48ae0a283450403d5317805644d26c3c5310e4626ec6c38a2286ab135c1aa50398e0e40e298acf2b0bed4c4e22986250c3e1cb432951bd89a6102c8de5311805e3b5a8ebc0410836475c02d530f8fe20a62986c5c90ba215da613c5bf0c56309a985c15f0e3d3e7e29f8f9ea1e71c24879455783f6155c2cc50d7836e435a984c1fb00394c1e19c868d0f2a1ae28ffc75b23fd46c60d2833723614c161689087041d4c0e0e686209df711e405391a725264c04729802d1f2e3bec06380f9062a47740da81e3003a1a6479a4efb88f2029c94993011ca640fc79a8efaa527196494953018ce6198423b4bbf825a2efa97fd2ff26022cb43a98b6ea6031d443b48b3ca5ff1d943b1874b16614bf601982dd03c931f66558c71025231f297dced9142e287c24c8a089d631d0c50245c58b8a15626dcc4c71b723ac440c52f981120f0c043503d805a40f402e52f7851a0f6a97ac02d03c20cbc8ee8f9723d9099e228826681d3118c07480b0a5e71a3c35c52f187760ed436c4047808e114420d4e3580560b141658e34a5df114c79c52ed844615bc0ef47eb888202443f5514585920b2c2059144a14f170c21e90a6a48b03f4922508385920b142b79082a5d7025401252e9858e229a84bc5c9212d4b9e029804f00393e062b78f80a5cb08a42ba52e380e24b862168f6493df0c1418182c9058e08dc11e85cf04f927ae4f589ef06da281296fc0291fa13dce16482c71ee542461818307058e0b2c08990911a3d437616482c721b94b0611092c09a6f1c4c69b52dd887a03527e8c2c90596102c7e852db88160b24165802b1fa14b662668d1e9abf10f46af870d0bf14b5e2b690289a7f047c69f519385fa0c2420143f98c8e122424285890b1e0fe21aac0a706aa04621fcc3f90a762ac433a872b2325))))) (q (q (q (ReplayFast.packedGroup 6 0xc240f88311058a0acc86f47d18d9a08ea32fcf9319063fec28f42b380120e2c453800907220cc418485f90c82101c0cb80c30c6a01fc0f887a505d617b432f865b0d221ce42db858f21ea07d628e92fa83e300240f981f1071608da03fc1a50f2e101a004c07f05660cc4004830907fe06940d087d103e607d45b2913a83eb07c40fa93668fa30cc415980090fa23a4c18480fd07fd205625588c48fa30cc4159800906120ffc0cb81a1034a100403f91ab09e21f4434891671d8a1e4c17491b3102a26dc4e3837b1365271e0da831103fa340a4d9c9c706e634e408489b3135e0a244df49c7938e27dc14489e0936f0cc4159800906120ffc0da81a5235613c40d0831100fe05c41b98d0321b6080430e837b13fa27dc4f086091b61205619882b300120c241ff807f032e06948d584f1034227ec40a9365136d205619882b300120c241ff87d10d220ba48b381b508021e4c0d08815139526de4db81091385205605e80c306620acc004830907fe068418888c7145a007414490db13cd1f4640a87d106620acc004830907fe068403f89f906620acc004830907fe06840d2807f095627ca3e8c81506620acc004830907fe06942008741032e06844f884e30d060dcc3628dc71126223444b8881101a1f4450482e90d360d2450b84ab14ae46945364a1785660cc4004830907fe065c0d089c086930eac1a44a09830a02cc0a28109142e26ea4f8c3310566002418483ff03420694510881505660cc4004830907fe068495c49b79a6246cc0898117136e002c215806e902b0cc4159800906120ffc0d091ab14260cc4159800906120ffc0d291ab09e2068450483310566002418484010e820ffc0cb807f235613844f88a6916260eac08483730d8a3ae469c88152366225c17486771b8d27c627083310566002418484010e820ffc0cb807f235619e452a81a10e82138433c91a310fe21144f88dc786e646b252aca5515060eac08483730d8a4c7c8d64ca3885e44f25e6c03b01092e3e30490c496cb074411b43eb802e08fa004cb8f0772481c03f80092366045c89d84391de500261f582b3034a10143c7920700fe46ac7e98b65179a10dc2168075001200348de4bcd80fe481c11d4b9f9f1205c25b2cb9f18f12d3621392d087d72e3c1dc920700fe46ac19883eb194646cc5e68c7909e2408c91e4b47968e137c2708b4c968f2d1c2718b64979b01fc651920701862f3403a4d0385c602f406182c5236a492421a843722c6119a651d0c107d72e3c1dc920700fe06841f58ca30226045c00b8f249947488c89d87ff00624b8a1bdc37b26c928660b88141025e33aa4dbc1711a0604f465143eb80fe4dac9038b8f077206841f592a5204246cc8d58a190a3a458c6418dc7136e43649ba8e850cd61b2c226848ea6eb284c95cc4ab1461436686c837313e212ac4fc50d989c2370c69c8759021227e26e3c51d204227cc50f8a2321b2147c2688e8514420dcc6e350d9866210cc22690f50cbe3bcc1734c83884e10ac28f4a19a36628640b88c8321b21c6c76c89f306e6288250cc9b91bfa197c3358719143227cc50489bb1442042427183731a7128664db84ff146612ac50a49b7936e285e25589c09373285c50c89c509f626e2641cc8302e14a968d59023066213c491ecef3231d286627e84ff14312e3e90382b300fe46ac19883ff1f3606940d081970cb20b9c17480c3236606dc971823f20462e3a903c2b300fe46ac19883b707fe3e6c0d281a1032e196417480c3076e3e6c32c82e923660b9c90e88a725c62e3c27890231f461e345a0802504f946f68da801d005a44ea87bc197077205f286dc3b703fa3e6a7e9c331017a3f4a799c1972479339e12f81bb226e08fa63ec04b089e481a60dc66d26d52f36216823a977f06940824b97836a07825c7cb8f172e2efc60d4b97828604ac5e64b8f86220c345ce8b8f025e2e5a3ffc7ff18fa339c09f92b898fb1ffc63e4dc58f263a026bcc0411b990ace15982a9054a0ab403f8cada65608da5cfc23b07d310b495242b380fe46ac15986970d221a6c5cf913b07d245c489f84f1034a32b411785ba9ac73d740b843e985661a6c5cf913b017a1a4403f83e903420a9c15185bb1af2046421c823a87d30acc5cf913b0cb20b1486d8b9f2276030c159865900fe0b146b183e917a5358e87b806d23792f4e115904c973f0acc34d927485670cc4173807f114e0cc41738dc503420ba41fe9021056601fc0cb91b31c7e0f9c05e80c31ac63ccc14e93751f3631645e9812d173d4dd60da81fd03c249242ba4d6386620b9c6e2807f034a46ac6b142b3844616e49b482b2942f288c50b85031375358e8118f648af349f420c844f0af134ee35c918d0f2a13c2656cd3b195a321269dcd631a7604dc6934d638256047c6b153738d4e1aa43cc53718ade16ea6e2d37126e935e66bc8d631a76048c6e24d79a6e6349c0978d78a6eb43dc1db8f3380fe0cc479982e6a6e30cc4173822126e21ab4355928524fa30a29b8c33105ce0b141f482e900fe4dc48265373827604846a7537185463cca851c5fd222e428a91ec3b924794dbe213843126db13d42a5446788ce1b6433a536b8d520eec7cd5369876e1aac0ff8f9aa6c72684829523d97ce05e28dec3b907ce46cc63c50c1866204123ffd0c10ffe31ac0978c748fff) (ReplayFast.packedGroup 6 0xe445a3807f00aa3d2c2a28f331e02284a03fc3e50a9501b602289cd00e6002416e866d00a207c41c88331058a01b45a389cf168e0fcc1f2879500fe32946638d91048a26f42718abc939f06842a5437b87ca284a036c1f1001201cc16e866d14a2011402a81a103e226e41568a270b75011603980c3001201b44e682dd0cda07c41c889cf008a27c40d2837a93e3325c2b18c88808b0cc4004838b03e219b403982dd0186273403689cf13e20b1405e80450246321c2b18c7a93e32e842b18b94939f27342358a0a939b01cc061866d00a227340368cb2808b46cc82c8f331f1a10c421a8044939b19b402889cd013632ca4e6c0090716014403980bd03e24bac02680550342030c16e8331014201d4214842d0476273c9448c58937b2b142088ada80e70cc403981048fb71f6c7438c6c8fb704d40918c6a80e71f6c0048391034a0dec00487db0cda01441c58cb300da26f4039466d866219b40d08105001219b40d0879300d2014419882c5139a0f8415682a313e23cec15949cd8cda06840f8806913734bac05047db83424302336c009072226e450d866d034a07c450487db027204fc678824b19f51f6e00483911372286c33681a50f2601440f8838b06620b1406180bd05ba273479991b302721f6c1278d289437277427189d094130694028800907e6152a4fac3b9076e2f324e6c0950076016c2a583e50f2e27c47138233011210bc9ab407f80fe27c24dcc793137228942578a0a93731e4c4dc8411142126e600483910f2626e44fa85e1139927d6004866d034a01440f88a0913ea0f946fd4a098cda06940048391139a10444fa8743077628524dcc9db095e2742336c7930cda00241c8837b1371272e4e58d80937b003489c49b98f2601440f880090722286c4e689bd032e0ee44fa85e1137228924fac05103e200241c58c5b1af63e6c0988d1b13cf030c50449bd87160d7c4de85e113ce045c089843921a1279e034838b1aa2295408f89e705ba35ec3ac89cb07e20fd46d949bd944a27d44de87590cf21b141a490ef1b8d295668d8d211aa11e4e3c98a178342285a513ce1d00111e4e3488009066245a435c8a17020a0f943c9877d00aa01340fd85b4942f1a44353800906620b148b486b907ea0f940828f9b043a4132509c1fd1f35282605e81fc937312ac50541fd937206ec0fe8236939736646618245193526e60dd9137047919b64ea89db095627420fdc00905c202f4061838b07220b143558f9b03f608ac89b86d91e6a19b2115c435003901460048331058a26e40d289e100a2272c1708d3b04561e5c1f289f18b76383c2d8422b866226e40d289e1139600241708d3b017a08ac21a805107220fa41c587d1045e4b9c203830d169527365098411144d272e1988bbf13711f464e585b6845726e40d2800907160cc41159059020908ae0048391137206944f084f508522d341f4838b06621f4429d8105018602f41158f01139a013c4f8422b877208ac0bc49cd801226e40d287d10a7640841c889e100a20fa44e685b693e308ec4e7c3b70d992736004838b13974da411d47d180120e444dc81a513c201445a683e9066204142a487830f2e0f943ca84670d5616c2233c00905c202f4061838b07220cc416286691ef24b1c233439f873e27341d489ce80a300244dc81a513c20e441f4838b21a20142115c095080d01461988009072226e40d289e100a21ab48b191b101860e2c1f4822b13964b1c2a4804107ca1f424e5c1a50a7628221cfc9cd13b227744ed89df0c1219e43a284e684570cc400489b900a21ab48d880c307160b141f08f9b1f2e339a028cc4300120e2c4dc81a5073e0eec1988783080e0b141158f9726d6014419889ca873f00244dc81a5066227c41cf4a0993ee101a4fec029154527c6170810480a30144673439f80120e444dc81a513c20fa41c58331058a27c41cf82eb018619a44fbc3b7047519a620782c51f363e5c0de801c873f19a4207866f005a0e7c88949f19e36119a4dcc009072213c43d28391071626e497084f2937310e47b24217842e2e5a4d9d22b13650e7e016804f208107c6004838b07220b140f8936b13720e7c4f085ec873f17141cf833100120e441c581f1201e416408b83b91f36196445382ea873f0b14004839103e24dac1c589b913e20d7c1598f930bf2175419886430c82101c1cf83b9076e197c4fc90211db227da4fcc0a1009a02324fbc9bb1442287c4f98a23021219e43a1933a93e30b140048391071607c49b589b90bf21e5c2a542b399820acc64281391a4d278619880c702090ace1598cc09373403c0d281a1032e0f8c70a83f5022e197c4d9c6a70d5a26e45e78c6113e2279a0f8c009072207c42fc838b054a4a5a0f8c33103e206844d98104938f4ad467a49b383e20cc400481a1072217e4184840706220b147cb8641136e3e4c336841b1b990ace091812d1929011602289b283e307c415987a5036a00b40f042b380120e442fc82b31b8a4444198830900fe0e2c2f689c70c6e170c20385ff032e03f4215811713c2279c4f8837b198a049468e49f193e204244fd875913e527c64dd87591385279e4fc8109138127861bd8d4e938f00241c88331061207c415989c70622272e162904d020926ce18483111365271e88f85f8936f10a421b85fe93671b3404442b38662)) (q (ReplayFast.packedGroup 6 0xb742a583e90f7e218c204439f8ca215bc3274345885217f42be42b3a39e15f2026c1a5055a101c1dc804d26de02345564285a22e4164159825987d21efa108c3b70546101a100c3b7054a101a0fdc1a513c20144004838b0e820fcc3cb878303f6080412c84e3068a0844355828514f22b1c5618aaf157e2fb41d68605231221f2142c4e307160e441af85df050a2f5c6078467026a445c5de9059175508461a281fb04b2138c100878300120f941f98741034a2784028838b06be3e6c0f482110bbe0a14233839f15062c4c5f683291d150e7e333867916ba0e7c5c28b51101e4da444e8ecb15dd199e36286eb2676224c1d6888116ba2fb45484467824604b40948c8b1aba4c446784285851e0a145488a8314fa4da431186051511084653c8ac715862abc5f683290d8219e41d6887d110a21fc44c87e5108a1c94108862b0dd50d16198800907ca0b1470781fb04b2138c0d289e100aa28340048055008a45bc05e80c303ae0f9416281fb04b208043c187970e8206944f080510d360e2c1c8835f068a3e6c1bd9356868b220c27186ad068a28541cf8b0f09462c4a1cfc3ad0c0a2e1460b90ba868b048c0968b9284b308043c1800907ca1d040d289e107160e441af8331058a096458a8b5f068a2a3c7078b530c0a188a1a2c00906be0e440d289e10e8209641c58b150f062d7c33487e100a22d6c562820107ca0a3c194821103d207b47cd86ab16a5096600483910716096402884af164509663c1800907ca0694028839104b22dfc1a28f9b0d5a12645b1434586620414004838b13cd096610087830f2e00241f2874106be096443e862300a200241c886090c0a0d144e98af326d22dd21a2c00907220cc41a28a9500aa28a21a2c2c526d2383c5404259901a2264505420183f61e0c3cb8741034a2784028800907160e441af8259040221f44068899068a138c5be8a0b163d0d165ac8b110d8e2e145c68349020e13e487b8a6684b32de42718b54840307ec3c1879700120f943a081a513c20e2c1c8835f06620b141008259068a138c54581f31f361ab42518b42868b1e5c2578b5684b30d142718a9715e22df458f8e0f04b22dca1a2ca8b15da2d645888e0f169e09663058622840300241c881a513c21e5c1a2867d0cf22d5a0fdc39f00120f941f9874107160d7c4e789d104b21a0c0fd86c5235a224c4468881101a22641a48467051e27c410044678f061e5c3a0805100120d7c1a28a73139a2dea1a2c7412345096e1d483468403069486041fb93a209644e7839f0f061e5c00483e50e820694028838b06be0cc412d86ab1f3608040fd810484b71a0c12d8b251642468c2ef866684b71a0c36090bf11262254440887323462c6458e8605051e177c318425993a2273c1cf87830f2e00243a0805107160e4412c8b1f16462c9c147832913a621f444287e90fca096c5749369163607b4108425b851e18240f583b104b509664e889cf073e1e0c3cb800907ca1d040d2805107220d7c504880d11321fa45058b7f16fa274c14788850fca119c57a81eb075209641a28077020e04240bc8a7688cf014400483910f062dfc3cb8b7d073e0a3c4d583f3008a0cc49b48b7703da082c0e08e7b018602f42338c0b0cd9282e004839106be0eb43638349170a2e34392810709f243dc5328a7526d218145384a0993a2273c1cf879700121d040d2805107220cc443e89d316f20a3c082800907ca0fcc1c589f1818602f42338c0b1425274e33e91a293a3273c1cf87830f2e00241f283f30e8206944f0805107160e441af833113a22d5c58a8b5f16b60a3c19486690fc204142338c0b042207a47cd46698d8e203444c8349170a2e343348a6a93a3273c3c187970e8206944f0805100120e2c1af89d116262c4458b867917da1b048bd49d1939e0e7c3c187970e8206944f0805100120d7c36289d116aa2d742ef86ef111a203444c8349170a2e343348a6893a300243a0835f0cf246b444988812345273e4e887830f2e1d040d289e100a200241c5839106be273c5468a9115162a0c54783ad0cf2139c302860915124da453e49d1873e00241f283f3008a0e2c0eb916f018602f42338055110607f47cd8bf91816090c5ce49cf80120d7c1c8838b00a227444e784af150927462578a98939f1e0c3a086830d8a46b4446880d11320d242578a9b14b227365c28b8d0cd3041c27c90f68ccf45e4377439f834a0cc4082839f08cf002416e87830f2e0f940d289e1008a1a6c1c883e90a761efc23386650af9119e0048391169a0fa416e80bd0186011434d8331058a19a478d84670aed0e7e00482dd017a030c3c1879707ca06944f08051008a1a6c1c5839106be0cc41cf8055009a07ec2dc8c590cd215ea1cfc39f115e276c4e8866d09321ab44e9437ba2c6199a028c00900a202f406186a707160dec81047d1a62215f23c9cd691a7e32c2369c3bb0e7519b61db90db0d99199e2078429214615f223dc3bb0efa101a10bc5c3260507c63e487db190231d408e8c9280e71b4c71940518662285c0824045801201143d280c70d3a014419882c500da04141f18e150cce11ea036c02d042d0116004838b00e6030c022806d00ea10b40f880550f261f420f8c66d001201cc16e81f1137b490c6f7466d80da002403980c300ea10ac21380450342273405e80510716) (q (ReplayFast.packedGroup 6 0x8a432786670b75285e0928a791a8a34bc50b862d1505285e0928a6b1a8a04f40b88a791a5e350c53a8a17016629f49278bc915132f1469e840b08a2299a53ec52d089230543db87af1a7a21b441988231a92095c2824a7588de34bc00f8d4714fa092c3d98e57042e47242ad8a751a552a16697801f0db61c4c6a3862f1dd616fc541cd3d10463522540c1a300b929f6697910d1a8d29e609e81710262049469182b71a8e4aa46a24a779442287c3ad89fe94eb00b49324a738c261e72538c3f51f3d29b664f8c00859311a41644a6b827e04946a04a698b7e201a20bc6ad0d56105a533c5c91c76164494a4a1784fe285c2b7904a94cb2dbc5b8875b1661296638486410bf1295e17f82fb0301294605c82d294530d7c76683648bdf17bc2fa843a944f289c55c8743156d289e3a7874915c5286e5738abb0eb62b9250bcd2f048634aa2c8c4c90862164250aca0b0bf9284e18f8ac8941b3e7433a47018dea1c0479a4a0b8dfa1c3c79a4a09837609bc80e49fb8d2e0ba2048c0912221144e289910a841707ac144820a82ab0eac75c81550fab1f5440949f7877206024f8c3d104820a62282c7231b0a184421185810a0a120c93e4425897e111c21249ed8496388c42d88650f761ee471880012219279e2668f0d20ea06024f0d2ab0bf9274e19092f68e731df439c49d18d8a0d224e7c0e90831043e077810e8df7092c37d8d72939b464405291dc8ba7174c1a98f648df7090c37d8d550ade35c23e4c0a90f9126ce242841e8f9300cc16e847301a51bee37d82431aa91bee12182470df605c47fc91230f9122768728180910b10e47e2905a8df710f42e490dd0bfe4a5437d870d1aa62f6479a81b7114e4aac1ab802d25ea07920fcc1f904f9105601484149107112412b87230c2121ce02585930835218625f837f09c9217e2208f90907312fc7f286e10a5236d4430482d81c60412407c5c30c721efa3f4c5c30a8a152c22986371e711f9601990d68fc31dc485447d1831242ba363c3390d6d1a0e1e18fec8ce30f0c8d7466f8d0a0de4168466d8d1e4572334c69122d50bae348833305d503be0778c9c8ccf1a3c734420f8d0e071487f820e8703116c1c046658da23a542fe466180520dee1178ee0860b108c2938e1e8593156c10b42c789d211da142c5bf089620e20fdcc0505920b1c14286710cc2301486e92c10afa31140fd860300a20c145cc8bf306f630fc2b1822f042e16d42cd92db08de2eba0fdc1fb189508ae1158b988aef2cec9918b3e80a34374028802513dd014686e805086f72fcc1278b9880a33114960805105920b1c5f9824f17320a1689c908080a30dec0288b99013600a416482c7227201c2028c37b00a24b045f9405180a20dec86e8c450b7e189c16482c7058a00842bb8171046e0a941424577804201442df837b0c4e3b8c61f86e30c8e3142028c051189515460f6930488cf095c225914086f70dec5d290dd25d50dee0288c0518960dec182830300ee09f484b846717e600b47e88c1e88cf311483891cb10bd0dee5d792db183d0ace16382c507ea0e5a142cfb71dc508ae96f8c1e84371d3c462405180a230fa0fdcf73180902f64f6836113f501464118c1e809f1edc10b852108d248542f5404d8a2e0f1c076873b0cd6124a022ca1f14421d0c511400980120114026804f03420fd407e83311cf6076c8b783e3032e0e2c1c882c500b6293c01f8f9702264dac4d9404f80120cc40fd8009009e0f941f9804d00a2011434d838b07220cc416280c3017a004c01f803b1f2e4dac33287990af618ec13e82368187103c21b857b0afa19041a240bd808a0cc473d80bd018600742aa869b0af6086c02283311cf602f4061801d009a0024027805107160e44115879903fa4daa115c5ab2655086e02283311cf602f4061801d0aaa013c34d80550af6086c320857c84370134028800907221e6460d85b8842f008c4168412809f0cc4004804f03f70b7408241f5881a10a4279847e80a7076c0ea869b058a414c89b822b00fd013e198805304020114027869b001207d42aa932b055a0acc20341f5866200241c58053040208da03fc6d91e69014e19880451cf602f406187a5009e014434d800907160e44162805307c201fc2dc92851f360dec7cb930880ff00241c58331008a39ec1c8869b00a2013c3d280c300a60f8473d869b058a01fc188803f17a608442bd85510aaa080a03fc69b07160e441428f9a80a7101c1dc83bb076e014c98689f680a70c2418685b90aa21f442be81cd042e3e144fc8ee0809f011434d800907160e4419881d722de0154027821b08ce02f4029807f0b4208bc20383b705660ee40048391009a1e94278936b00a219bc1c081f480ff4aec2044053809e014c214842d003a27dc2aa8407045e15ea026c0450d3600241c58391066206944f081fb009a075c8b780c3017a01fc3338055009e4db421689f70852007420385551c5215da10dc3090436101a333c07f008a01348b780bd03ae1a6c21a857d0aaa4b9a03fc009072206944f08331008a07ec02681d708ce09641c5807f080e0a7494b4467855216ac2038309046501360d28331020a0cc40d281fb08ce08044f0800907160e44061804d1959119e19881a508ce0412142c665250a1f44142857688cf00240d281fb0722011434d805113c2) (ReplayFast.packedGroup 6 0x11f4352865b0d324cb44c98b0f074607ac6078ead067630040f786770f5a202c3fa888d10b219bc2b186f10b061b1430183c112a119de06b80dd020a066447841eb87461a9418c82bd038a07ac143866f0fea1fdc3d6881d01ae03741ec88f1030a0f1c9a3455186fe2dd43af8e8708f2154472140b9927a02e44b54551957e457472586770d1a46542d1846f12da24ec480896f06321542743c75b128a02e472ac47912e52afe55f893b016a2352721c9710172250a6fdc4350852103427a8d4d8d1e11f23b0c76113461da44c647618ebe1d844c44cbf9bf632fa170c40f081a35341708e749c6710d400c81191a3a0452660ccc10eb61d3c4d54b7796ee13d2715c1a3116d389e35486c900a23cd2712c6951c47103423b4e1f886a00648664e1d92ee02e44a447178d2e1b3c1c787169c1f103c8ef4c1b8036003c60d81e4977f382c5df89889c171da43b389a09bf737ec4c7874f131537ee3b387551351371e4be849712e137164c28767132525ee24b897a9b6b12bc4ba4db3895e255a6ccc4af12c531b6206840b18d9361634d857c9b03103c346857c9afb103c2ba857d0b5a3f026bdc66d20421a3c065847c9ad326844d28743134535763a689a09aa710d434781f49aa32dd400780190196034c0d2866d17b1353e21b801b193534fe21b842f1a770edc9464d39803621e2698c5db122d34a648e87571235349e21b91be9a4310a400780749a3b14444004d03886e006c152c2a5047131ee207840b18f533ee4c885e1134533ce207801b001e10242ba82df03b933c65ba8437003608e411e82110c2e0e3419c8ced99da33c44c78743131933c63a68759135533b64d389a90e8e262a673c38b04792ade476894f156e2362663c27d04710bc600d800f2389084e207840b0c2a3812106c21305e20832644cc89134e1d9c4c64cc5893225e2661c971058f1a541634cc193521d244d34cb196ea32243ad87491c1626a2656cb7512ca258c3a1875912ce382c4ad4cab886e10a42d785ad0bed32762008c9b871a08f2649c437085216bc2d685fa991712644ab4c898eb61d844c54c8791be1d6c4694c85886e006c90e840119030ed411f4c7b8c26165263ac2fd1ca931c6207840b12be3aac47f4c6d8a1a122a635c6a90d923cd2337c3190cdd318698d8e991945316e1c588a6961f2c3c4934c0f981e242262cc40f0036003c865868d0af5306e15d81dc982f24bc498875712653006600899c981f23fc3ad89069803266c3ad895e97a72f4c4d289a10e9e25825fcc437086a0ce49788402979f2f3c4d189a10eb625825eccbd9131626343ab898897b32f644d18763134d2f663ae875913412f4e5e987530eca26a25ebcbd70ea61d7c4d54bd7934a1d244d14bd392ce1d2c4b14bcf979e25943ab8962979f1d943af89a6977f1d944c54af3866a2bca5dec4b5093a25fa5d5c40d0816231425c849f115243d445d4ba18036003c00a801922c12e760078015209d2e5e21a842f22c6148a5cac1f70b352e4e460860511912e3634e82ec970b24e41b6894a96ff41744ab4b5f96be0d8c1b3891e96a710dc5a94b7d96fa243c1c1895296fb0da41b6891e96f7129c4ac4b798852003c0384a15886e10a450a4b778d3a11f25bac40b1ba52dce4b5897316e3103420584b9093e235487a8968902b20548b04b6f801e103400c80fd22652d9601182471fd201aa5b1c94b16bf0dcc4b24b5d85fe3aca5adcc7f18e604a46594b59899a4b725abc53d1e2d2d562e48351267a08f25a9c01b04792d461ad88a6969f033c91b80ca96270b2c0579120955b2c4c5568137027604cc63a4b47a49a32da5a1c13f1a212cfe3c486c6964f13448904ae588de3432569cb2715ca2b5c3a58ad295cb1d443b18ae4964f2b74570874d15a12c9620c846101a92c8e2078fa487d70fac08c4b218c56092c23382570002390a542c33b1509167e2cf9168963f0cd41548eba963b0e443c6832d054a487258dce8f15c52c661db82a3162f06847974b15836e454a589ccf3155a31b40a08c9296231a6494f4b0f92661d6c4984af59ebe005c8d34aad95ea4cdc5568caa95eb33cc6464abb807a47b222ec45d08ed1a1e07280e10a450bd619b83b70ce20c54072852285ab0c7434381c505aa083c3fe82f515752bce1db829d080d2b6e34281c305a2421c56d4af18f2a4572577c75f05260f6a574c0ed1c552b9e0e3817e95c70e8c1ed4adb850246620a2d187028a1f3c4094ac98092107a563cced142e32020a3c145142e051a0aac10902a915460e28550958b0c748cb4ac389c633b255bc109156d2afe05c80b711a12af634381c526092aee3d480f6957306847124ab781b205520ffc6ab03fe0c52557c61b03fe1882556c135027631c254dc021049a01aa54cc5570b32103c00e4a978b8618d430d4a9581c243da513c47308ea3daa50dca2714352a4642d883517f92a3e2c88e38951b11ac10b4a8b8e1229f2542c1f30ce12a0e2b1821684b31c4c3df888504b129f616e8d7c94f3174c8904a7596ce2da43ad8b2a94d715048b94a17824a29e45e48bc514d604c46918a171a96351453a8a6da07219045364a17824a29e409e817114d604c46918a171a8a007c6978dbb1a8e44343d98e57049614f43a080b3150a3b1c278842708d2085c8e4855b1a7a34ac02088230832)))) (q (q (ReplayFast.packedGroup 6 0x256c15288d3028e0b460e180db12ce20042868b7a854b2dd40a2875901b6256c0e1896702ae061421b801b03320314401907882af2dd40a287590386036c152896712b6055c400850d12b2129c71588d282af2dd40a2875901b60a944ad8157033a22da0abc2a5028a051e0c280c5803210d408d80db11ce252c3628b630692042440888130ff21f3c0a384d909c6255c06288d30ffa24e423c831f0166465a062c3ab057e070c06d896716ea2f3c06c815701890a965ba81450eb206140e1801b001e005400c815519da2f648b083bb03362ae448a88ed11b20e1c0c6894f057e1b141d589d1156e204427c80c5241642c430b898703de24aa0aacb750eae06140cf81a7034a230c45588c9115205540c688b482ab03641dd8b750eae230c15f86c506e60eac1a48155102213e4062920b2162185c46081ef116108fe1da832d071610020e2c4d908fd05160e180db086e006c4b189a90776051419681c519ce10020e2c0db12c62dd44bd82a517b105164a2838501b6258c4a282a5038a051446f80b5158905165ba8bd91316036c4b181c31352061421a8429001e00640d0819711e20454279806f09c206344a883ab02122b1c0598144838b2dd406d8963038626a41528bd9086e006c3fa880d038a237c0cb88f113a2254436a932d0471071607980db12c60a944c584350852003c00c84f3019612b472a41c381b62dd439081c519da0f646b487610e86258c11f81c3054b069c46241c396ea1d0c4bd86c116a60ed44a286850852006c0078019080a101c1af8335066e247403a890703ba237c06582a5038602d43d58cfd19de31bc44b813904961bc2152c317066a0b440e18906847f071406d8b750ec21d0c4b1872107b235a4676843700360cb4152820111de08fa4bdc2ad118923be19683b50716100a152c32d16ea1d0c21b801b030a067c0d288f111be03644778951076a0e2c152840091df1b04206840b06e6055427c8503091625fa029c38b00a501fe21b8435061a0ed403f47fd881a21223e9c40b1b991d863e98975038a1d844d347fb86120bf415687d5834e101a3e9c1c50f5312bc4d343d98e961d144d341c596ea1f4c0e283d90cee1f543fd93070f511fee5ba81c507b219dc3a287d3260e33a23eac9750e8a25c21ecc3d90e8a1d1c4c443d993461d444c641c5867607144ca87d3067210449798974838b0cec0e2867712da0f648b1897a87b30cec33b83d8838b2dd43a387d3067210440e292f312d507163e983390e42006c007840b0cee408449d87d5034a392c1009195251e168c6518929120225bc30581c51b151f560078015232a01723e9c0db16ea25943a2867712c2255c19d905c81b72dd406d87210e9233045eb867706761eb64ba87a9882226523b0c40b09761d8447040f78a1a1b7a06dc0db01ee269c25d84a311c2458c4c047618b961b7e251898081b703dc4d58b75081e103420586df05761a34741833b121239d44ce876113460c8414981ed12a61a8c636915d057e0e844c088e101b63f6a36fc0f7132a19dc20889748cef003c20680191af515462d18c7a8a1f265c208897687b325b425888da86770aec2d48c5885c322e420888be854323bc20888e8831b1b549968d2682af055c3098617180207bc587415783d22dd45e7840f0816166c60081ef03da2c3c60783c5230a0a8427c827d00ee055c3ea834681ef2dd43ad83c9001e00641bf80f70166143c5e78c89198238cc1ec80cb11be40fc06682e1031a25441d0855111e20f1c28890b1067515462068109028a136423b43d996ea143c6448cc11c660f245e780b306fe1d6c20583c111e2062433b83a5018e172c4a2855112fe0af418c919712a21a9406e87f50fee1b5440087ad0fa6207499684f902ae0f6412a8b0e8cef0624059837f001e0064069897305c2138c4a883a102120512287c00f0032143c336902101a5143e0078019265d0cee600833b0d462dd46448cc11c660f245e780b306fe1d6c207840d09b211d473a8951057e0e842a880c711be0c8c0c68145021223c4658850f0c2e25fc58780db03de1e9c4088e708aa302cc1bf800f003225140658319232e1fd440689d111e20f061e3819926910cee3518b75198232241e48bcf0eb6103423b8e530d3a42cc996894512fe2c3c15e8319232e0e8c0f787f50f5a037447881eb878e3fba07bcb750eb610d4214840b07821b7c07b84f51a1625ca07bcb750eb611e407b8551128903de5ba8c89198238cc1e48bcf06fe1d6c207840d08160af418c91970fea03dc64385cb12fe11f4352865b0d324cb44c98b0f074607ac6078ead0676300433b81ef0f5903de1bf8319232e1ff43d48b750eb63224660840d031a11f4859897f01b603da36fc3c118ee40846fd847906fe2dd43af83c91c86168c2d785a91a0e1b8436f84e3127625bc480896d0632465c2a681c5244e1fea683c39d1a0d390e20589711a17138c6854d1988222612674c991082225c263bcce9078237ec5ba800f1a3231dc3708ed71bdd33a61e08dfb08f2102c721871d09c604b44bb8e3319d1390e6fd840b1a150f061e0902116ea1d6c2a88b7708de25ca5bbc40d0d3a11fa2a8c435085210345bb43c186fe2dd43ad83c9086a10a4207840d0816154426c84f309ea37ec5e78cc1128a38cc15e83190d0a02d464385cb12fe) (ReplayFast.packedGroup 6 0xdc20a3c753028d0c763cb87fa862f0ce423d42d5805e3efa168c29f26bd0afe3458b3e857b118428942bb889e21ca152c3bb1cdd013636d804c84bb0b1497a41ef89923b3a0d5c09f035507ae96c871083970bfc9394187845248fa0c1c42d20f5055e9428f84828f189c990411b8a7636e2084c04124dd037612281ca818b103c2059344816f231c026c04d16ea04240628bd9016e0ab406e40b796ea04240628bd919da013405b84370036101408d8cf120f208f208dcb750212031406ec01b001e005400c88c50eb24582062c109009a02dc0e18b75001e005406280dd0776046c203833502f9046e08480c5023626845ba84370852051c4838d290bfa177c1178dee828f013421b801b040a08e400780150546016a08dc04d16ea070c08480c501ba1d5c08d90c9094625f208dcb750eae12ec46e40dd93521d5c4d240c58212013405b81c3086a1034217840b018a0cd41548b1f16ba101c4d483b9245e124c0f540c58212013405b814701ba241c0628ebb066e12ec46540dd801e005406e83370235037606e88df064e25ec75d840503060cb41af8931128a2b6c48e40dd8652061c0ab8ebb080a12ec1af832d01ba23420abc2ad02ad061e0c184bb119d060e21b801b265a1b5411e41478212013405b81c31352051c49a81870401051e0e181470212242c0f7894913520ca4028804d016e060c19b825d08060d7c56d892084bb01fc34c84af12ed07be0e181091352014402680b7086e10d4477869b0db23cd418980090305051e08481c3028e26a4287840b0976238c2e581eb8946260a0c3c337030712ec4714147801e005402680b7028e05f619b805c82af12ec4544147801e005408dcebb055a016a084c677009a0ce435380b7038604245fc840306060eec79a868d0a1d042608d8677009a070c08493070a1d042605b804d02360d7c19c847b028e19dc19c800f002a017402d8af1204208443468157082224b44818917021224fa0abc9011252244c084893a828f19dc15d82a705c1046e5ba811b0386051c0ab840d081e1a3c73a8b5282af2dd408d80b7009a0ce40e1814708f61a9c1dd840304fe07ec50a84350852006c27681571b020aec894868d086a103c20680191cea046469081f082af2dd4674875d02ab34644b5411b809a0ce402680b70402349a084c31b15b5037656d88cc818b0ab4456404d8386036c5ba840f081a259c0268939018a03744ad875d12c20cec2a8815712ba257c469831d0822255c3478e751d7a252c47f836d03da2af206ec0c501b6070c4b38c6d12b219dc24b8956818b036c206840b018a0374245895881bb036c06cc4a312c5035e0a88d22818b036c5ba89630eb2256c0268939063e0af40e189670a1a14444ac88e701ae252c1b680c481af037406d89630d3e2dd45e781c312ce103c20686d51cea41e499686030c262c3c60083af03de201442b85830932257434c8956818b036c0e1896716ea258c3ac895b0a22006421a83430236036c473804d08160e5c0848d34809b070c06d896716ea103c206902112c61d644ad80d91cea01344ac80d70a22239c062818711a61ff464540d781b6103420781c312ce036473a894b057e02dc81089630cf22dd43ac895b16c61aa41628f350d7e38cc34f8bcf02aa239c65683c7078205ec30186170c2605f44698077161e300406b832b075207bc405854704ba225c26c827f0de217540124155881a103c0e180db12ce036473a80b72042258c5ba875912b610d42148149018a061c46987fd09ea151a026c40d081e070c06d896701b239d4810896316ea1d644ad840b0a1a01346fe88e7018a061c46941458852003c20587931dae3cdc9a640d981b61a7434d8b7e816f036c5ba8435085206140a280b701b2256c3ae896102ae13cc810815482af0cec4ae866d0822255a0aac93916ea1d744b088d302aa12b44ab415586762574206868f08fe3af405982d511fd036605b80db028a19dc0e1896718da256471589570936234a05bc145086a10a419c81550cee069c27a815701b24a1c05b40d98386232205bc3e306be006433b81a5034e067c19c86a7002a31b4078831503d2036445a9021016d036621b801b21ce41e205bc019001e033421a811501b22394468893b021202dc56140d9857e006400780cd085201bc21a8115157e07ac27188d511d225a418e80d9158a0eac0c141eb958e042445541838d4a38820abc019001e06940668429034e01bc21a819f022a1ffa0aac1450386055418183bb076a01fc1f189550d2225241b6817082ab055c0a281551a42060a0c6c40d0d1e11fa0c1c33b136e070c21b84350852006c11e823f031a306c279898f124225244cb84e1038e272a0abc155028a0ce42008435085213cc21b801b19ce10dc21485fd1a422dd40e18147028a00641cd8c1b1aa220046c08d531e06055c3ae891b13221c742f08a5482af262405c89850e3a176c68d415596ea070c681814707ce051419c8d390c021ce20a3c9a50eba263a0a2cb7502ae051c0c181450eb2070c0aa8ba083070ab40d38bd8828f055c5ba81450eb21a7c0e180db081e00545e7896712b60a94469832b05a2252c15f8147195a0f1c28881eb033a180c30b86130c7a18e477b8e330306196c5878c010aea035c1d481ef12ba201442b8582828f036c0a28b750eb2)) (q (ReplayFast.packedGroup 6 0x330a286c2a51171126634a8c6a89271d2c3b1898e83e7103c20581f30b290a961528087081e006c007840d002a00642498b750a1a1aa4364849922c2180446185990ec619d4303c68b1189180604386c90d52103c20680510cea1a2c5d54499810e143424984691cb622ec30088c309ba1262300c0870a1a396c45d86c90d520a94207840d0b3219d43458499893223122ccc1fb051e22ba286c49316ea021c464850d11861d2c2a6d18d1189143623484930a9a137619d82e08927021c00d800f002a00643c7878910290aa65c98c5e83ef124c0fb42a588d2021c00d800f002a0064456850d054a232415488c309ba15463c787890de113760438b750e96231473e85ad05c10aa604382a90f1a1374170450d915a021c21b840f0036102c2868ead0f1a326c630450d915a11a421b842f0a1a186c062854d895e2312286cd3f0a1a0cd4043843700361ddc64e450d886e103c217840b05520a7430f8eab0b420b82271c4e30aa22692271c6090c16266226ec5ab0be2192a25ccda7249637ba259c92b0f2e249a249c4f909f6124c45d44ad886e10a42fe41c5809a1d0421b8429081a17542fb856d038a1bba250c437085217f467943c19346250c1bc896086a70f044844323932a24fc1bc895c83ef13fc45541f3886e003c00a842f0032102c5578a990c35021e0438600816f24340bf891c810f02dc46380871186177c45740eb881e3612043c0b7086e10a42fe808681b3103c20682c525a9021e05b80870c7a102c46188b7115e0a446d040c989c62e12061c0d912b1021e061863d010e231c05b8437085217f40f9833504662de4622804d086e103c00d840d085e22bc11e80c906a60e2c459802503ee47bc4628b410a1903260b880eb0192329a0fbc04d0e820e0c83f8171142621fc1fa8d7306a202cc42286ef02721f6a043c8c7009a1d0405b81c1010e12840eb88c5115e19b44594087918e013406180b7086e10a4207840b0bee311404381f706460314703879a864707040268741081e103445488b7117e230419186811c02213c421884b0f5621fc44a866f26aa22cc46286910d4e19d445786bf181107de21b80b7085217dc06181f30c7a07dc01291ee83ef030c46381f3016e103c20584b2810f10dc05b84290bee231c06181f30c7a103c00a842f081607dc256808723de12ce25982290b3112ce02684370036003c00a842f0032186c3be87830de112b66228437085e2a1435586a91682319c5c988c283ef08a40fb801b001e45a40f241f7816e231c026879b081e030c2058e0703821532061c0b7085e10dc0fb86210916231c46488b11186230402687451d96227c42a8881235222fc25088c520fe22cc0eb869b018512862d6869e83ef231c02681f70f061df439c448b881e102c5ca41f7918e02dc31e8437085e22dc45888c30516122c25684a11162230c14583a3009a1d0421b840f085e102c4628679064a12cc30f81f70b32168435788710c6112ce1928679009a1d0480388b506ce3fca256c63d116e02dc461828b180a0134354840f081a1cb43958675095a14440c488aa891718f445888b7016e230c1458c05118e0134354840f081a102c245872d0e5619d4256853f1ab112b645b80b711860a2c026863d086a10a400d800f002a00643d19161018a1a3c46084ed1172181c26e8db0891722c445b80b711860a2c026842f0c7a10dc24587a30943031430f88c10c0e36aa245c04d081a102c3bd848b118a128c45d40b7816e231a1d4cb73075212cc256898a875323641d488de8937128446b849b11a9128625c849b094225aa25cc979095a25a224fc49f0eb225e425c897e893f236446f849f11ad1e4e21a840d085e102c245848f01da147a249c40d081603b4249432b86560c8c4b146858d0a19e44a24759894e12844c5449b8936125446c40b78eb202dc207840b1d5a01443c947cf877a229a3c9c721086e003c00a842f118201643bc8793150a1894458860b1be11e4e390840d081622ac5cb8dfd1176140c6e54779881630a23b0c1f323dd064600d800f002a00640c84759919201343bf87790e71064645b9161032222a21a3c963068e2542388c9a7096a263205bc5af0e2202dc3cb87398036003c00a80190de11c4631e80db0c8218ec21b801b004a3eba1a3c6c507420d9c1a346f197564582352c1f3264917862b18da887bf0c941ef881f11021abc33c867b13291596206840b1ead153606d8741118e230446288bf116e22bc33c83250bc2153435790950ac9036e06d804d12c9070e02681c313551a7e21b8429081e1a342fe85748bbb177448f8d311235177667d85df0bba265233bc9a3086e10a42fe891b0812383c0e089430cdb0e0c0bf463d8c0208bc31e4631918601343a0840f081622fc2d885db0b36180c318463d8c02231c31e88c3086e10a445785fd0bbe37ba31ec43700364a8a300c00f002a016a2c1c0e113ed15e627e8982841f0c6c10745518c0e267a289c887104211ea286c6b10ce9138e1bc8367126d11ee19083a106ce2bba230c3a106ce0f6a1ecc3a726850f0647d837911fd0ec6207840b074e22849a186031c0a26721d7c3b1267d06ae71a81aa83970c1c0e5407f877601fa1d5c68d1af90ea62558b70870f172486943738d122942039c6a900e50dc6020857886930e3c5c3432786fa) (q (ReplayFast.packedGroup 6 0x51619683bb0d52036436a89530d7e1a6c4d380b9134601bc21b840f0816071c5ba814517b2381c0d38c17080e0a9c1a2890904b6070440887e30415071e03784370852003c0b8818b87e60fd40c4c5fd010d051619682c500de2dd45ec81a70806101c50a82a70b7233ca05cc0b90f02013403782ad07762ae40a288e10976269a0a2c437003642e411c40b980a202e43bf80db217231ac24c83df1c221a5c15082a916fe0c941d28145095e24ec4b689290312244c14188371bfd051634b8145082224ec1ba8912828b0ddc1ba891681730b840c5837f05c201440c584dd16ea1dcc05c8627028a1a141d08325074624f41a3871d038e07d443f907e83eb10d43fb88450cde0b4c37585630166261434c81f4838f1c7402886a9081e103435f86750d3226148ff81c712290d1e19283730fa223b42b283468747062c1708145096a0e8621a842900a213745ba877309e6102c4c584e1073a36da1b9c319103e20743fc884506e619bc37686ef0d860cae8458e5923350bce49e84b51289086e76986412699063e0aa84a916e505160a282e100a2062c26e8b750ee610d421484f305e6262c2a889510436264c0c784e1074225cc34091ad0746225c46f882106560f72179c051031613745ba877305e610d421484f3074606ca0a2c2e100a2062c26e8b750ee61aa421a8429081a036439586d509e605141798dfd096a0d1a1d1c0c716ed0d1e2518978828b006421a8119131625440c784e10742051446f832b068d0516037840d081637f44bf81451baa065427e88f0868f0f7440d880d068d0bce25d84b511b10b86028818b09ba2dd43b98710817302e40c5c95b096a258a05cc051081e103426e8b750ee6062c4c5898d064a19e405c89850d5e104443f888712d61fdc4108461129e39d434e893d17f6245205cc98b16ea1dcc4c68679064a014435483a30d5e21fc44387f7104211844a786d501b224f41bc80b9232d062e179818b096a0b844784595801e005432386410b5600940c080e100b913766448c6b09321a4c6e2841112d61d9c4b942f380a213744c582f3074606ca1efc69318d50e8e4c58325081e103424c86991912263473a8679129e1abc747846085e7262c1928051130a104433d896b093232241ef86af05e60e8c43e892b10a2084c73989868aa31aa4207840d0daa39d406c869d0551137625a84b7177a458c46f42e18aca2ef2152c06f0852003c38483f5010f01d44dc407183f609fc203406f854a01bc03884dd010d0aa610d8972810f021c038c60100e1086e2088992810f0b842cc82a516ea086c03780870d260aa224dc41111b50dde3498697127d01be1528b7500de021c45b88c306ee1d9446283a98d1631ac17c915e86ef0a945ba806f116e230c3a988c8854b01c40378087086e103c206842f0e821e2c3ba859906ee160430d8607064a0ea416286970936230c4648b93074e15441ed835f0b2a19d436782a48b2b0c046088c630bae463a2a8c81b1132207c4408599074e181c1928377010e01c43c587410d5e195433e87250c0a16521d4c071010e1dd4464859900e2021c3c583a9116616641d38607064a1d042a88a628c0f01c4043878711890dde03880870f0e0ddc462449f858a1a5c33a437786ee021c038878b11851256357867d1ca625c21bbc3771182125424f859900e2021c3ba88c9116622b41d38a450aa30dd4457449f892a16643a085a1116622fc457837515cd126e2cc8071010e1e2c1d4449580e2021c3ba85990d561a5c207840d058a19d4367854d0d7e1d04205849510fa22644648b8f0e4a4d044584495810e1aac34b840f081a0b1433a86f70b320c943a086af0cfa394c45c437780e2021c3ba878b03e62302038c06f116e01c40438435085213bc34a849516ea1c2c24d88b306ee05c224dc08700e21bdc381870b081e103416286750d5a0c0435389fb093e10d42148e9683231e4c712849a80e3003c2148071032115361d383a112a9137e20785f10af912ae5df895b12c61d8c4b04495892a22f21d4c8af0522230a152c8af06c622d20fbc2491ae506ce1d48b7322c612ac6624191810e0a940c886950d160ea20c8c4df00de0a940c881b317be021c21a842f18d622f4464850d03ee3bf45f4450d881e103437c854d0ce9137e45e8b7500de0a940d98191010e003c00c85990ece18f406686070eaa01bc2868bdf010e1544635864b12ee387426f464b886e10a4207840d085e0b1433486751e8207c231ecb75010e1a5424a459980de22da26fc4df19ed154603780871c16389c65f450d8d4e1aa465f449580de22dc04387690eaa230c154ce2711910a96043801b001e005400c916122c6389445d8495117101be1548087054a22e434a806f001e006c00a80191c4613a48b085510a1a0bec64245518036006400780150aa2021a286c2a9010e0a9445c869500de2dd420082f9067231ac462874d11910aa66a7808680df10a4007806f054a021c21b8435081e006c2068015085e006413f850d0f1a1ddc3c783fd07e607ec45c91611192230c34a81f70a9a19d43558b411dfa0aa22a6c43500321b3c37b811918f1143613f808703f6143434a8c6b119216640438b750e9a15322ccc599117918c631887510e96262a318cd5d1311180604382c7881a0b1a2ccc087081a0b1c2864595881a) (ReplayFast.packedGroup 6 0x372a07bc31b15790326064898f0af223d2064c0c911da13ec47540c989fe140c4bc407f8172070c07b879d00fe03240e183f502e1032605c81c301ee1e740378799055a190406440f78172070c06c806f086e10a400781b301ee1e5c14185f7010d03de05c80d903861e6c3208647036601bc064cd21137101fe05c81c301b201bc21a840d085e102c1af81e90f3603dc0f182ab00fe1f4c320863b045208c401282d120664d4418583bd1d5e48bc0648dcb1356260428188f280ff01bc05c81c303d21e6c0e280f703c60aac207840b1d5a081403f80d91946084c6f88da71ad60f3c63889670c16249a109c06f055614941af840b0c8208a4118802520660c8c0c58cd50ac635fc6ca825704b624ca0f1c00f002a017207bc0b9038607a43cd807f0a4a0364037801b001e102c3fe85cb06463734320863b0c8e4bac02a818b19aa078c2db8563042635fc07b825b04ae365212dc4b306f2248a0f4c07f038a0d7c05c81c300de10dc214840b0f2e17dc141825b00aa07a2141c437085202e40e187970bee01bc20582a70b7617746eb425b8172103c00780150816017419a83ff06120edc69f825b0b3637c425c84e3125d01fe05c81c3038a1e64037879d055a0d7c06c8437003601fc58c8c81162d01fe21a842909e6070c3cc806f0f3a0ab4028800f002a006402e833507fe01fc81f8478838b02e40e180d9086a10a40d984f302a906ce2a0815596de11e206cc0b90a1e07140aa81c30e821eb415480d905062dfc3cb81b28507104433c86c1064a1abc43f88451812244a06cc0d90551082e2058dca82ab0aa40e2815516ea1e2c0d941558416071402880b90a1e0aa4037840f08161d043a7874d16fe0554156831d034e1944327859b080a16dc1188a0b061a1f52105c1c50172102c1058f430385082e0e280b90a1e0aa403784370036082c5bf82ad0f1a2dd43a68155034e326c202420b88161d3c7a18b74838b02e428782a9086e10bc674874b04160a0c5bf8325074e0a243018b4101b210449aa887d10fe22643fb87250d7e071449d8dff12250a2605c850f055233a412d81f3095e102c4b786051bb10a0e154820b0172143c674874b16ea1e3c0d9425b8b76122c2d8420b855233a421b8429081617dc3d6825b0b62082a12dc2a90f5a19e405c850f0d8233a43a58b750f321e6c03781f30b760cd4153848b0c0634fc752835f095e25b42ed86eb11262234440889926aa0bbc85d420b9bae176c06cc4af12d9030e24d88d48173030c21b80b9085203642fb818b018602e406c85dc83d316ec6e6418f8ac63cf20c5c40b1b9d03de36f89a681b3062c06c818b0eea2dd407b80c3017233a43b282a88317030c7e18499031d03de07b818a81b3036424c41c5881e103424f418b818602e421b842913420aa44b184990eee07ec5ba862f0bf6311207bc0c301723f0c24c8ce916fe1ddc5ba876302aa01bc0d38777018602e4354840f081a102c2a58dcd0dfe16ec11784048187030c7e183de81b313a498040c38172103c20680c3059a036407b818b04b607144b986991cea0e5a0e2c25b03160d7c05c80c301b203dc5e7840d142607140598bd512e9071605c80c301b203dc5e7818b06be096c141831f081e41fc0bf8a1310fe221c0e080b3108a208414481c503d215f4105869912e10a2621b84290bfa10220f4d07f10fe211450980b302fe0704166806f081e102c0e2857d0d3224a470385b900aa2afa0e2c40f081a17542b681c503d239d4362894c8507103c4b289570d3241fc0bf8a1310fe070405988450afa07142bd425b8172030c06c80f71b3202e412d84af1341096e06180b901b203dc0c587a9179e096c25783190d120d7c25888df0506207c40e87f9108a0b4c23881890ddd0a0e037820b07b624c41d288f10a222f9212dc291095e2472105c28b15c5062e05c80c301b203dc207840d0316269c4b2817106c2254c73a86991b69062e07b818b12c60de40b841f5881a48420c5c2cd081e10340b88379019239d434c8db2831326842ef891c828b0a7c11c40f78f0601344d38783009a01bc0d383bb059a10dc21485fd028a03dc3694145881e196c9a685751f82089c111840681b31c4405c80c301b20e140b840d997b22dd43d183f307ea01bc21b8429001e0622061c145009a030c3c182f3017210a40a2804d01861aa40378437001e0364394818b065a1a6c207800f002a102c17384ad03ae15d40ab830f00120172061c14501721aa40fa893901b21b544a581c716be030a0fac14503ea1aa406c86d50172071c061837d06ce243a0fac14503ea24341be817083eb02e40a281f5127225144a1840f081a082c36289371cea1a64257893a84170d7c026874103d2177c48641f586be02e406181c683d319e419290670d5d030e02686a901b21ca43a0840f0816381c24580c312c226844978905050e07d2061c04d0d520364394848b0816103c70386d50186249c498892511f2144c5f640c3809a1aa406c87290916030c145828911fd030e205840f009a1aa406c87290b3607a4245872b0de61b54061804d0e8207d44a88907064211ec83e881e83eb19e41928b1b0d5d051605c86a90816269c4a380d9028a036c3958729038e1bcc36f41c78d3610dc214840f0bfa0d142ba81d70b71051635480d90daa254c0a2836f123d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d408c825a816f014c34883330d721a9c162850c80ff014c35382c5081e10343488675066610dc214807f05ce02dc64981d71d021bd42ff40b7801e005402e82f10afd01fe02986a7058a103c20686910cea10dc21a8429003610bc5058f410bfe17f419d85a90f22086c27981d722520342029c06f0852003c03f80d900a603ac05b85f1010e014c06c807f016e17c420786930aea16ac3c580b900de003c00a840b00ba06543c98b97036503ae03782ab0c8e19142048e0f1f8103466888ddf0252351205bc0b700a6036432387d2816f014c06c807f017210a4007840b01a202dc02980d90f2e0fd41f280b9086a10bc3c9851900a6036403f840b1b9a372c2ca80c8816f01bc21b801b016e03ac58c823881d7014c06c807f017210a4007840b01a31e746e685ab0c8201d410940b780a601fc0078015081637342d5805c80a7036405c806f001e005402980eb016e03442dc81450f361e640d3820100b9051600d8437016e0344942807f0d26103c206800f028a48245064145816e034494280d9028a3be2068c0b701d6014c06c807f017201bc21a840f085e16840bf82311e560624349857d0e0e07d40e380d103c61e4c1ff851903d103460378055001e00640688707085e10dc30d878f03e61c040fd8bb512e2255c148891283e707cc0378707086e10d400d842f0d5a151429182d1047107ce0378437086a006c00c819d022a4aaa0e3c30d06061c020c4c07f016e10bc21b80b90b42186c07580d90852006c3cd85fd031208e20bfc229016f03ac02980d900fe02e403784370852103c00d800f03e605fc3cd87990bfa071c0d38575081239740ee80b7066a0ffc18583b516fa0a0c4a2417f81b201fc20786930aea1de40a2d0dd0e0103ae06c827f03f610a421b80eb0bfa1c0400d806f028a102c9428c2881d709fc0fd80d90e8201fc05c840f081a102c150817f05121a6c70780eb250a16e40e086750d7e082c3cd82b10dee1b3c7028603054a0ca415487e704190aa644388770c661252152c9a912c624744a8854d06c61c9475b89d2841701fc0bf82890d3609fc0fd840f081a02e406c82a11c1e4a1433a86bf01d616e43a0806f086e0054217801908160a8c310859b061e0024105936313520ebc498420b881a102c25d84a3091e235a0bfc0b900fe0364150827f03f61d040378437081e1034217820b11ee241c48589050d36383c94285b90cea0a943cd89090546177c31088f90c1205fa152c6bf120a09fc3a0806f0d9e23f415282a3075e23e2152c3ad11ee09fc207840b056223fc702832506c6180c8be83da854301bc20782a70f361a4c2be82230ae9082e00d800f11ee077448388fb08123be4484838304150a2606c807f017201bc21b801b001e08140ee84091df243f43cd420180de10dc207842f08162c6479786211a09014e06c807f01720804029879b07e60d7c3a08437085210bc2fe8289016e10242d0861b1a4e0626975876082ff102c6ed40b78d3607042b88429086e17f43a0840b016e375c0c4867702fe177c4a341898312269a144c429086e17f4207842f08160d142ba81c103ae168405b861b054205fc4d389a91342266c0c48288854310bc21b861b0816251c4a489431282177c144c6051bb5014e100807f05123f0c0294289a50a1282029c0d9017208043cd879900de069c03f8437086a10a4207800f081a0064250856700a603ac1a2869909ea034c03a8e1f03e10a0e206840b095e128c24789688417242448588f711f6241436085df0cfd014e00a801900a63f02100c0d900fe103c00d800f08161a4c384857d0aea0a0c100827f044633940fd85b9250a450c1348e04840302e406c820103c601fc349840f0e1215d4105857c8507103c206830706261be2105c70900de003c00a820b03463c52105c06f08523cdc4dc420187e60a9206cc07f017201bc2078b7503861a4c1008bd301b2069c038820b054e0cd43ea8405061a282c972857c841702e45ba820117a6036403781a700e201fc0e18693081e082c2bd85751f8223bc453420b96ea03640378bd3034e070c21b842f08164a14105840505463f3c8c9815684171a4c207801b001e0e445058e7680e30be41818070840301fc05c81c30d262dd403784370852103c00d842f0be2137c2ba85ab04163a7c38d8201197e3d0479b8213225207c40d18060842701bc0078015150226e2105c07f0172070c349840f0be215d421b84df041616ac1098e890d9e3d9212dc06f013e358a109c1c309d20144037840f001e103400a86ff17060c4c180805d034626e49678104841701fc05c81c30d26103c2f885750b56137c5ba806f086e003c2178cbf055a0e7c7e78b1d1e3d080638d83911f8107a60cd80c90415036631889a90926269203fc7d301b201fc34a80b900de10340f486ab0b6e015410982c70d5616dc114806f00aa0c040078019197e38948568b750e1640d20f4cfc301b201fc34a80b9081e103433a81e9040232fc5ba86f71c4908060f4807f01b21a54207840d1f8619d436787d3017201bc21a8429001e10bc00c840b04b6172c02a81a1066e146408c85bb152a1e34156820100ea27e212dc0d900fe1a54206821388fa01fc3e9800f002a01741148b450032032a0f4c0d9058e01fa0f1c4ab0f422dd203fc07f0fa507162c181b38192) (ReplayFast.packedGroup 6 0xd169209128867708847264339a5fa0b7407e90f0866703f40b54329805a029c0db801c864b10f48e942a18e821522071c2dd006606dc2e78f65162a39ac5e5834b1e9e0a847cb89cd01c603bc07842ef887a18dc1774323805a043a190c00b1f050c262a0864106110c7e2e4911a84c7027c13142b58c6e404a132c63904ca21e49ac82b50aae0f9c1fe8e3d0c3a114c36a873a863b0994808427397d63e5a131c1ab16ad022679f8a168027025c7fb92c304c6004c15a8089010a0fc40e6815b06b90326139816501910c6e006805c828b17243df8144862f06dc0a243098e0e4dcc53643019c7e0b7402a80ce81ff44b407f428185022baa17cc44303e90bce2e7910e81b7115c2e186351682036a178c4cd070d0bbe2e19008857f0afc6d683d302e10b8617e829285a7131c22a81c285a3114c8758efc859b002c84942c7888242da15fc3cf20c1021e384808680cf019c60c42ad869a46ca041c6210106320a007c00f15750aae0078a668553003c2f742a7801e4b9a152c00f1fd50a8600786828527003c89740ef801e03ba148c00f10590a2600784148507003c9ab40e3801e038a12ec00f2369096e00793608473003c71c422b801e4b3210dc00f04b9084e00790528423003c671420d801e40a205fc00f017d082e00790648403003c88a41f9801e3c620fac00f1c5d07ce00786ca83d3003c36641e3801e30920e3c00f1c7507160078e088387003c21d401d801e00720d9c72d0a8904461a58273047501be00785c30076115c71c82771ee2044478385570c3e189431b83c70a2a01ba0ccc00f007606dc7368f5f0fc9064689592bc81b7003c31a85c3087a38e406d85910cba161c5a58558831b003c853418b802e0294902410f801e39b40db8f5f04e23d3c341810e831308f41e181f882ff1904805415588ca44820a2c5c913c103ae2638e1281b7003c2e18457087a2a3c80b40d981260324137922c8193024c5e640c58df60f52061c7490e9e28c205cc4e9073902de27c814f1b0d01fe19781d71e5501c663a91ee80df003c7bd93350e75014e9218a8c809b29cc3d1401b9eea06645e6401987ea1e8a007c00f0031005617f8f58801f0134029800f002a006c02e833d0d161a9c7e18f3500e21ae200dc01b00a601bc21a840d085e102c8ea819501f6147c24781b2809b014c1d480198816373400c804d01b6006c02984350852003c00a807f00ba08a48b382eb14d62dba03fc053009a0064348840f081a006c0378435085e102c07e81950346458c334851b1b96032473a83988033006c037804d01b602640298435081e10342178019081601fc07e8195034637348b18dfb022a1ac428d8dcb019239d41cb87fe80ff102c6e6800f002a01740298019019637ec0c685ad195616bc0c587ad19d2030c2ed84b112d9013600d806f086a10a40078019034e0684279804d07ea01fc065806f034e10d400c819b022a10a427980990ffd01fe00d83f500de06840298339001e006434882e902aa0332026c4350032006c037819b022a069c0d08053009a070c4799021131a10d421484f300a6103c007840d0032032c4a38d5300fe25d473a8e9112a501fe029868b0d1a1eb2038c7870dee064200dc0530d4e10d4207840d0032102c03f868b00361dc43c38c1f0cea1c043678119086a10bc205879325d602e200dcb75016e006c02881fb00e231145ef862f07ae258200dc05300fe1a2c00d86a7081e103433a86cf018a0e4c8c68052818b014c03f868b18d602dc00d806f086e103c217840b018a0ce415f840504220ab415384030c420eac18491c0818b01fc05b80530d16006c5148170816f031405b40d186ca05c2062c435001e2f7c68f8bc5023e3b5c5cc40b780a601fc353868b081e103433a86cf16a501fe02986a700de01fc05b81c301b60eec19c831700e20ab450a8402816f01fc21b842908163734043c6410bf901fe2058dcd003601fc02986a700de103c20686b30d624bac04380c504fe026c32381fb173a19d405b8e7501a2036421a800f085e006429d86871ca63b0a06cc0530a8a37ec07c928b086a006408a8d6281a3458c21a842f081614640e2879e818b021c029801b00fe102c03792eb03161ac435986a7086a10a4207800f081a00542178019137201a41158675016e1b540b88d9f018a13cc3c985191ca6372c06980c91eda31943cf85af00b9031621b842f0f221e541e0862b01a20a4c1e783531aea031430d40d192ca0e1449c40b780a610dc21a84290032046436c877b09e62e7a043c06f0852003c05b8086817314646e5817b019102de00d807f07e60e7203fc053081e103402681c301b60eec19c840307560e6c3d6868f1ce9006e02986a7058a103c206801b00fe1be4810407f80363484037807f13724bac02986910666103435c86bb0316191c5ce8849086a10a427a80530d4e0b14207840d0d2219d421b842f1e8207c49678d810bb9006e69080530cd20054037807f25d61a4419982e71b8202dc4dc86b90afe191c3a09163031603e400480c7044209fc35382c5081e103433a86bf0036462c158859f01721dec06c80d11236248448c83d9122103664d589a307622592068c5df1b8d02e60298669002a3484037807f25d61a4419982e71b8226e405b86b90afe191c07c8009081e103421a80190f3e)) (q (ReplayFast.packedGroup 6 0x28c510400f80de3d9c00740b1864e05c2007c4df089e128403782c5021e010425984830b8602c469d83ff001e03ec93f90dd23b9003e0378041005a113c259805703a643748ee800f0ffd02c625082c5021e0d6415280fb00de01041b081d31f760a9c23182ff01610d8603785730082487c1748278854b01bc020802d089e12cc2e1805703a6437401681a9078e0a948ee4359821e2ab217fc44f008212cc1ac4155889e0104259802d1fa200740aa80d4858b043c25082ff05890c8e109836101a90bfe03780410ae60ba417f81d50b86084c191844f008212cc037835996a22c4a191c0b10cd62eea162c06f058a113c25d42c580de00b416280551e3d0b1608784a100de113c02084b30b8643741628225038a3bbc7dd81f308c6138416080e92242134c1ac8116858b01bc13cc02d1e3d07ce2278041096600b402e8fbb03a603bc8ee410f858a043c2278041096601bc24181f3089e0104259802d0b8634ec1ff827913de0c8a1ffc02d07fe3cbc5ff42c580de0b142278041096601bc0f9810f089e01bc25085730906170c69d8b17005a2d3a087c10f00de0b16020844f09660b1227ed0190141043e2278041096601bc08781f380a20c8a087c4a1089e010425984fd03e601bc01690ab1dce043a27ec06f005a12842b981b9169e15fc07e84fd03671e8c0d9879a89fb17d418b8239889e01042598fd1047113ee01682250662015a1bcc37909f61d943a98a3289f728ac3a78a2e89f328b4515875b1401005600a92b289c70b047dd4499893205c21b6cb0b15fa0db459b44e1878e394226ec13f1a0106360c68ca08943137427084a100de00b411289fb220113862fc84df889e01bc25dc4bb1ddd1376898806e89af0f5465e44d194ea13445b68765165d13463af875d0eae2cb225dc6151cd9030e51a80c31d62280a25cc44f090a133c20f86130a450dd625c8374821b134408644a180de1284028844f008212cc19144b994ca4c745b68749165912ce356904286eb0dd46e14279a28a09e21bcca0114061d2c50343679d46467c28b8aae817b27ac05e836706f227a2256c7a30e524032255cdfd1f75128622785c3168201bc25082c5858a0c8a176cdaf05da3292251c20102e10f1e1e383c30c41128603780332201127e65e8de5027e345a24cc499196605046394499828604f46864201a0560804659439199660e4465a426b889e09aa247cba9022903c686380f083e717d40f98e8c87071cb429f87a086fb1a548634369a5fe398c5b3874f16550b6e0198011002e029410a81dd05b60c541348fb884d701bc110826a864f1264555832715fe0da45864147967615dc59a81470eae2cf21bac48f06fa2c141ba8b2e86fb0e0c1be8afa891f2aa456a8379156509ae31c826b091d126e8818bd11e5912661e48af9155512560538033236e034a247d08d07760ac2241cf8f00dd1196387867484732ea406a40a3943a1d5c50f406f8146217c24184650146123c11c806f104611c2249c8231b4d123e2418465091e01ba248c1391b19123e411848b8272377a241c45500dd11960378823014640ec6b8406f8146307c03780a3195e372481d81391acd028e2e280a284cb208c66d40a384ca11945ac80a3104611ee65b8471823e3512232c5c504ca208c6ef80a304ca208c09c8cb6814709940518461904635c222bc02b06dd10ee76a8e650f35099605185c504c90bbe52b916c84cb359c6578265023e34f4178926c84cb32bc106cd6702723722051cfd7014506360a18da281470634411804104ca10ec17784551b22203c6dd8b591046113c0208da7187e336c6218df31a8a379c224852d098a05448a792550f5e00ac07e87bb0f9620cc95890450a0e094c24180a316c240fc1064455904632da21dc18d04ca2d644118cb702e210d60958d4484cb10d4132818c886f377c79f812d1a8909964118cb7104630fc6ef813f1a2204b41328d44886b05c40c68823085f32dc0a18dde85df1c4c6dd8b5905de18dc2a083f514961e7c3d1857b0afe1cbc5b0919f03590bb60968d3284cb00ac07e91351e62476c053903f02ba056416c9293218e067663e8314831b170c13282ed1b9a18d466a87bf195e367c0c68dcb02e23d1c22484f902e213348968491085200ac07e8e5f1e6205248b38b65094a00d40ce8058885305c420ac13d1a110bb66e68caf1b92050c0b882ed063b04b469e42ed9846307c17641cf819a073c10282cc84cb027c132809f063910461268170881f478469e440d9cc2332a205c6591721100e152831487fb0fd42a143f38c6e1c2453843e7850608ca11cc43d099a08e21f2c02d01fa476c89a815d1df50f7e015929a8743135c94c42eda1aa0e8213bc021003e33fa100c12f18fd036e21e82ed0d3a1c3427a406f81b6115c21e85c300de09dc879904b239e28241008e7f0c490f6e65a83d9887a3b5c006814481af053c06b43c1942e04ac67543b1848e0ec2164c43d0bee0b2427643b18f7e05c21d7c15b23650eb67308d2e8757420c5f943a99f1641321d3c0a720690e8e0b4884c87430e1c7fe84d509ae3a9a1c8c52919790e16293886086ef04b467543739d023c7a1b7c0a700390d963ba90a886c705c415f92171ab50d8623280b084a309440b8435d8ade3f32039c0730a390d4e110809f1cf10d1e9858459038d) (ReplayFast.packedGroup 6 0x37ca0ecc6b5021f051c6f940ef83a6087c701821503b203bc564406f80de043c515874d145d01be5118a1f0e962872007c00f238e01ba0a2c43d0289076e1248388833308440cc41d79a6e09620eace470719065e0cb858283a30a743b041cb8d2e0d220dcc4470a0906ce0328a6882ef003c9894175801e409a0aad0dd055504563168882821b019414240e5827e342206ac229005a43b47cb8e15014221d2056ca7f05022a1a007c00f1b99020e11f8f1e80e7276c4ee874313bd01b61e8836c80b7150c76c8374801f01bc007805b25d2113c2c58a970d9218d42e18e9b168215bc0dc806d03961cb40f385b320421a2c7d889b30ce901b631a844f0b86162c74d8a97168215bc7e381b921520d943f08777246212b411381e7090e2b2202dc00f0c6a4424037400f80de00b47e8844f008212cc037800f087a06e42e18f7f1f66132c26491210bfd011618686631ede229a007c06f0372113c2e1800f005a01042598045056a455c02d80e50a9601b419a80730442101c1dd83b91a76035432f84b908c901ce2e181df18ae407c749838b08f2403c0869055222501b603782b50a9600b48ab844f008212cc0dc806d0e6a03540398675090a4522039c2df0e1e0e541df865e80db01bc15a854b00e60894016915700da113c02084b303720c5424481cb01061c3c37e80ad0ce9020e80792d70bf101ce037802d22ae01b4227804103723ef40ef8c5705be04547b3808300ae0414632848900e605d2041c44f008212cc050817701050456037802d22ae18e481b811481cb01bc22780411e4503562e186fd069e0432041c3150912106202dc06f001e01140169157089e0104259805b01aa0f8c8ee8083008200b40e882a681ab01bc0dc800f089e0104259804500b6039419c80d481cb00b48ab80e505be07445d4821b069a057408b40e5805a455c0f2839d0726005c387834d091e05648ee40d580b601bc016844f0082020c0e889cf0039020e037802d008a440202dc06f005a3bb4022c05b01ca020c037857300b6003c879835f089e170c301854701aa1b1c0ce8155044208940e98af3080e0ed41dd83b91a76189413d85f1008a01041448418808b0284022419d85fe0b1429b8d6e82fb035c9538ccc81ab003c02d815500de074c06a817d00dd0556007805b010643cc7238154815b02b4444415580de06e42b9802d04722c54879854700823c7c16e81d5064603bc23c82910e4d020e02d808301cb01bc86e844f008212cc1ff40d58dfa0552041c00f00b6020c072806f03a6075c0ce85f101aa0e6a0cec5c306b217f2072c06f18b609e2041c00f00b643cc2a1808321ba0392041c06f001e016c2f8808302fb075c0e9839501ab035436b8154810701bc007805b21e615cc04186b7005a01040dc857304723c7c16e847904260c8c16080fb0e4d03c6227804109660aec70a805c81cb01bc007805b089e010425985c30bfa1bf4890805b089e010459240839c8e03c202dc06f0ae6113c02084b3005a003c2e1842b0be617d477380e50106016c3f4854b0e5a2abc0be86bb036634ec17a81f282fb020c037800f0be617d401680411dce016c2a582fb07de06cc19f81f280b7113c02084b3005a170c02d8d3b0012069c02c405b893e0104016805b008200b454040f1844a0b5c1f681030681020e07285f50be601bc2b9800f089e170c07884630d76020c69d84831db6101a041c06f005a010477385f50be610ac22784b3022a020c24f927e82eb122488240838be61104215844f00de170c05080830e6644842428c7d02ea146a08ac44f008212cc0378221056209ac13484890c32072a078c02d00823b9c215844f09660fcc1d183611c8e1ccc890848518fa146c70a81db02c6477418a83ed0681039600780e501e20ff42a240f180de15cc0be86bb0b86113c2f980e51a7600b40208ee70bea12cc25d80f1080e1e640ce8729036a448418a848706e103c625d817d0b86113c2f980e51a7601bc01680411dce15cc259800f012a088408a82dd05b644a45e58315093603e4078816b02f50456037817d01ca025425d802d088210ac26785830522005c08a81f0899f01bc110802d267112ee037800f0b86113c2f980e51a7600b40208ee7088212cc00484a1038a47740568a78894348345a3400981f600245e58e1482fb03940378041005a08940be40e580de00b40208ee70bea17cc2158573089e12cc00784630d7603942a185450f362a2c0ce87290e5e11e400b81b5224236f418a40e580de003c2fa80e5093f075c1ce40e5893e01bc2b98463001e1aec2f985f50f4600b40208ee70882113c25985c30906128407282dd01f22f2c1ca831510024602072c02d020a0a44072837089430104037802d09fa015a24fc06f0ae6118c35d85f30bea1e8c76c84d108820104227849f2506071224fc4a101fa127a250c02d00b90a365958ad1051a2a4a231c00f162a01ba201c4f908061d7c3b28a308807280c3ab8a0487ff170c7d983c7899e2c9a19ac3351f790e3674086bd03bd076e16b81d503b6100a1b0ceff0856113c28c848514f10d661c688a6808b288c4f980450c450bfe2958d76858b14c42948d6c854b368c2948da4833b1ca439791210092007405684630339028e15280a2854f03bc20c42a5821e28bc3a38a2c821f1d8c3a88a328147))) (q (q (ReplayFast.packedGroup 6 0x2f24675806f810228ba009c03f002601c40378071007e004c6cf8451252205c40e384cd025634ba009c03f00e207940388da324b201c4152801301521c8c01f874100e7003c2e481110e7a01ca04bd01b098a3502009c03f012e004c0388d9e80df32845e083d880273c2422881fb001e004c03785c9038e327c3e69016812f00fc04b80131b3d025e04b803f039a004c0f2c091194107360b8803f00d2004c0c6409783f600fc04881cd1942025c65b41cd807e3c240fd8fad00b607c46d14097812e08b413341ab857a071a0b2c09302c9066e3328ae082cb1cf48c28165179902a601f800f033602a40488cba8153003c0b8813d0151066e948800f007e024465d8de3027e02a67ea8d14810300cc73681b70ba63fe4040801d0152448206dc9f5080101c6009803f801e00fc06d8deb19b2369412b862d033605c41e881a5196a3e646d28741186e00246c7817104820f440078deb0c5a06ac0388ab48337036c0cd8fd71969066e06d8c3718764a4402d8ddd02a704b46a140db9fae1d040f28723042618b40a9821b044631a4948817107a20734129929102e21724007812b1996133406d83eb20f228bc0cd8b38839b18b49488171044e31a206dc4cd02e207040078f0d1e1e332406d81cc844f2a6c72089f0844707941098153043618b422387230e82095c08a929102e20f44120909b02e20704007814902a231fc2668f0d1e1e036c63981cda0f2073210dc62d0e82088c12b929102e20f440d28b99001232620d2c2470349054e10981e50436054c0b8820119ae050c63442018c5a1c8c3a0811519660e4425f81410dca1db463988a5107613948f0820082a7086c0f282130c5a1c8c3a0800f02a631a41218ae1044b1cf48c291ce82a7086c10981e50e8204541c88b9b02a62e6402d8c7e82a7054487188470f8a3ffa08ac2570c5a111c39180070486453c8e187b70f5e082410387f110da1eec14c81150c1e3ffc1e686a30a9e16140a9900284371d0410d8171044a002464c81431b19089661781431731088e5d28009199d086e10d8bf3193236345fb805b043f04b4695421ba1ba0022109c1e5007e1d040fd800904264a4410ac171194235fc2088c0719a207ec223800f07aa1ebc2e487bb025634bc26681c708b2010410d814900fa094c1f5835b042a476c7e284731c6e115a10ac21502e1086e0b88f0d042b04f46804213807e32846d1814302e207ce60381fb00b607c60968d2e83cb1d040078c4b197600240e9929102e204ac6a484cd038e11640208df103ca079e01580fd10d60e9a0f2c171001e49720e9c00f189a312c6f1810f02e2016c0e5c12d1a9106ae22085c9058e17f494b86cf1d1906967bb83d483232dac9058b2a80b7172403f90c2807f386c0e98b9b007e06ac65b403f83a632d40078cbb0e461d0413f81fb0012326401f805b02e231cc1678cb7039611bc296809f0e8201840c8810303ca2c1c58192f3034a051a0f2c52d08de2c1c2748b0283b30b948b3832d25fd06ae117809f03560ae20e9c03f03a6027c11780611c52293c15c8145032e1c7a0e9c03f001e016c04f925703a303f46bc8fa8839b0b3c584405b8e821c4c3df83f1224a1b448108146807f09fc0fd809f007e2e6c02d822f039900fe04f874104fe07ec004803f02e2050c6c6842f1db2150c7ef81911a1a11e4167846f1601073680882b9076e3d320e5d20b230a304a01fc27f03f61d04954803e821f050c6f140a3a2aa438a03fc3a1070d01ce2a18b6a80b709fc0fd8741007e10bc0b8403f801e00fc74a83f100b600fc38786b4807f01fc01f406f821e369a01fc009007e003c0e6806f0806482c051819f20d2072c03941cd801200fc007806f0bf2445c76983870e6e051c0d38ad3039732dc99382ec80df002401f800f0bf21a342bd86b70aaa154c17e82fb198d00fe00783f10bf23b4c39b8e47028d0026004800f00de00b44538e6d077a4d4413e8f1f1dda0bf401f869b071e084c0e580a705d1071699c8dcc821f18b46f8406f80de0d7403782230012290c97688a70d9e0e3c38c406f9be600240878713087a003c74a81b71cda0c5c01681c5111e0fdc15181d1205e01bc0cf8f0c838b39f41b9410f9be6003c0048e95114e39b4367810f07e207447428e8d03bd043e45386cf1cda043c74287191d1a1a2c0ef829f06f1043e73685c9036e49dc0878379053e09e2087c1b70b9249dc73e827880b73b642a18368801344240048049887a478a004c0090092016c63a800f23de39b202dc00f0092482c02d85f90ae61b1c04f8dd30a8601ba077ce6d01631f3c9a84049801e17e42b98049200e3832024c10f111e003c2fc85730d6e0bec17e804880ff11048f1405b805a003c004805b039a17e48eb809f18ea4014777405b80b61a9c354814718a9016e004800f039a17e42b58573016201040778e031d6a01fc20f848100b503be35a8ed90a8613446d6828d01de02b4559828b153d03be020859724422222058c5f90ae615ac0e68009001e07140e98eb500fe03bc0ec8147200e02c20eccdc3064e0ef480e41c5801e17e415891850ae60762004c0091b99020e04188a680133d9c0e684170011012613e8e6c8013445c0e681c70bf215ac0e6800f03ca0fb41f180490012128470181c520de47720f2c5f90ae61ad476c854309a2) (ReplayFast.packedGroup 6 0x964134c13b199909660b8820d897e0194224813b0fbe11846ba41b39b92014c7f08d67027606cc0b841ed9e6e4644071842d1f5d06ce6b38f27024634f20d3cf270246332a08bc409248636446b88f27048a053c0bd8a5e810333346678245027605c4793808103d9014e0298caf00a63724029820d04960f54029813f0f66395c08b8d891a12422c096840e822f04fc684812d07ca34f2029c0bf022e0094029882300c632646348cb3265232ea031c02503360f543db87af0f66148472b8267097e096403184490366069a133cd8d20e2378a12cc4bf00c611240d9812d1b2a352409f908b23c23452029ccb7022e377c0cd8052822f010405f802d022e208c1148875267200944dc80fd034611e412c8cb319764afc293862b1691096612583d50f6e1ebc43687bb22ca073422382390365045e65b80411bbe2d0c09683291a89044e1a88117022610c416084f684732ff42808ffe81ff41d407f4225a42605c2111c04108be116c1b8801c8437050c09f812d02e2344c1998d4684273d447d741efa00e0e5a0f2c2c103ca034a0efd1691c92077a072ccaf01ca372200cc5410e1600620f6c17b14c103461c980d083cb399c065419d833a28720d3cd750272378a031c063199e337c0d3914e83b3363466b91c31bc50736664813f19ad069e2238890833709141258c98829b0264874410d9fce4d3c23f40bf9bce02fc0868f99004a33646f48da5186a30e465a8023049601ac3db87af0fe221b43dd814d0323092c31585bf04ae112c4f68b211c622ff47ff91510c1a07b488e80370766400a086c0bf13fa36946f48cb5137204340a6c14d1bd50436125862b13b102fe6ee810d1fc205346f58da51bd218ac6ee810d005206446c782291b96010499c8d6f1bba15142358535169211e40db80be83233f646f4410d804a33646f48da5186a30e465a8023049644343db87af0f7214843f8886d0f7605346f5862b2406095c71889ed021a2ff47ff86dd0dce454401b80390aba13041d98656829b208c6e541118f8a0432070c409048a2b62048c02304961dac886406f8b8a00c6048803100261d040078deb1ade32d46d2862d07ae01bc2e492910762101455a4091995200c465a80131ade49b49488ca900df004c0188d6f1bba04e465a40318b8a0244037803100261d040708723252205c420282bf087a1d040078665167218b409b8ca081c3003c65d800f023e35246268c4b0e8249b421e8713064a1efc2fc81ef0d32171a048cca900de004c018809101c213340889051195d0446948926c81c34a44007817100e61c8c1e9843d0a621d04150800f0cca2cc487d8a6f029a3aa469e4091806201bc00982a1001e4a440b880730e460f4c21e85310e821994598813701c231a2039c137197501be018853100261d04007854700e605c4048806f0276378c3168da2812332a404840e1829e0bbc5374091806201cc0b8813b026e32ca039c0130e82151c0188531001e01cc048872301c21104988866516d618b46d181351a01038601880130e82151c039800f01221c8c29880e1044a2daa070c0910c5a02de6d180b582723282048c00f1bc600fc0079311026a3452039cca900e50206793817c80e7004c018800f00e6020404880b51966355c0918c7e816b04e46ab80a9823e3502048c27f03f61d042a38531001e172494e873d01222e6c65b8c69029e29bc03f817a81231d042a380910272335a048c7410e7a14c40a780b714de05ec0c0911b06a200f4070829f063608f2040c00f00d901ce391806d9bc600fe09c8cba8063004c3a0800f1aea1c8c039843d0062356c316929102e210141b18b390e7a401c3688e9505f601b445393148063004c3a0800f1aea1c8c03980310a5a10f401f403180e64a44040852d0e82003c6ba843d0cca1c8c150913f1ae20244018856f2541024667a817101223552040c74100e6003c6ba92910e4615242968741010102460ec92c8810305c46b88c91087a003c3328ad7049a36fc6aa4073801e35d43918741033a151c0398d5b0c5a06445b5822506c501ce6548d6d192249646488d711ada2f8c5ef812d00fe348a038c43d004617e488b9174807f003c01f406f880a0afc595403f8cca4b12009c03f002601bc0388bc11efa32d4687929123f101c61ed8d43252247da037c013007e01bc5e08ddd196a426492c406f802600fc6a18ddd012204b465a401380e201bc21e80a9002618b413f8723007e1d040078bc1244a3df46b080af20f201cc0b883d1167208fc1da840116120cdc0408a53016a31ca040c171001e091c0cd4073a5b20c94856847d0d32357a038c06f087a02a4009862d0e82003c0388171062e01cc39e900724161cdc74a82fb010101ce0b883d10c5a1c8c59c8a2f034e14b45b54071a52201be009807102e20f4403780a90c5a1c8c01f8741001e01cc5e083910a860642039c073012232ca039c4a30fd62862038c06f002602a401f80910e820e44316872300e501be05480130c5a1c8c01f8741001e01bc0b8807102221cf4803920b0e6e3a5417d83af0cb60ba4036411182e2091c570407180de01c2040c65b05ce01b2038c069094501be84c862d0e461d0400780710b92044439e8ae1048636346178c33142e01bc68640718c5a1c8c3a0800f0b924374088873d15c2090c0968a171a56)) (q (ReplayFast.packedGroup 6 0x379c12b8541087a1c1c8f98d45208a1ef4413807084f7336c0078df11bbe09ec5a183e51516128a13dcddf1686364407e802b229e1ebc3dd812d1ffe052489a8d44842703bc77641959a9204b46f1405380a600f46d44053807a014c0ca81ef93fa368a0cac03d00a606546ad81b3827605c40919218832b3f8402940558cce1062029c03d00a632844dc80551ab6009408f8d2f016e02fe0988d00816f13340d94055816e356a029c03d00aa36b405f8ca107ea0654385854100321e7c6cf839900a60e720d0c427086229aa0cac02519a2368c09f8d01005603f40ca824f1afe29f416e8705169d065623584bf07aa085c3d787b51f4220fc2ec8304831b1aac20e4055807a01540b88ca1026e356a02ac03d1b5a06340b88ca1025634bc12883d50f66395c3db85210a82367c6d388231b5616fc0ca8d7f005a43a402a8258832b178492d908a809f013c1ea418d807a06340b8416b8fe221b43dd819082a3092c60a40f1a3ba03c2057c5410e160fd400c8f170f3e0bac0f7408b9e8a11d48c881b701c6084a02ac04101fa150491192d9005a065402a81a10e3e3c3c1909239015e292c6158fa680a7401c4119168807b014c05f803d02a227f40128cdd1ae632e408f8d4702d6364c93684cd1ae604c4689808b1e1905ae65c914f0f5e373c3dd935b02d5054601e8053017e37dc7cc802519ba32e4011827b1a8e0a046c98151048e05c43858a7d024a344a0a8c151089201ac3d787bb20623f2c03e428182a211248a787af0f7640c403e8fff0b7a373c1298df51f9237ba13dc4cd1972009466e811104f60524140817124be29aa140c023048e01ac3d78dcf0f763ffc0b5427b9e1a1c7c057827b02e22e2c6a6801884f73c3409e8d12822332e40128cdd1b26453c3d787bb022205247ff816f9b9e05ae0408df4822332e478691fb1a25022e83a91fd02d500f602981111706044405f8053011600f2088c0bf004a014c045816f19c2365c0888cbd00522a8c02941118ac627b4088416f93fa05bc01289b904f633548748cda84f700946348023049601ac3db8521199e41c466f826519a909661149338848b34444118d1482df27f40b7417d8b7e0caa0b7c16f007b00944dc803d02f605f412c89bf045226bc14789b0807b00f46e68041099a00b412281b319a509162668e5f0e3e02ac768403da5b21334114824514ae09ec6328ff5002200f483b427b94ae41d40c0826786260f7a122c229099a00b472f871f0022005c0558ff5020a13ec0ee416f93720094133816f02f605f44df862b048a208c65d92711ae909166578d3d023e359a0b7c267033626e401284cd02de010441181b3048a09ec8a6800b19a506ce0158e5f20ea22720b7c19b137200946c481b308d2133413c827b14ae31940b7870b06a245341f483eb001600441b586a500ad09ee77a89b11a4a053c64842799cbe41d48f3818084cf066c4dc89d684b311ec6b84245833627643158d25197506ce2b18217195d05be0b88d2525a6323a045c02500a63e640458cbd189e314c6708023221a045e3db87af0fe221b43dd8191022337e46f988231ba5022e08880530a823e6408b802d0452022c07f88231dc24ce465d80fd034218ac558826702e209240d940ff9f3232ba045c229005a092c011806b0f661f1c122862b0116208c99c80f301fa222468a846f02dd022e1258229005a09640b8824b045200b40958c1f1846374469e82c3011609ac684846f042e156c07f8f5484d700b407e92b120b23cc41718fa6848b092c12242679716399c23e84f70992109c5354259971611a411cc63f042d03fe6cd85bb0b6a19a42c680fe822f04440298f99004a02fc08b882304b231a464c8cbb00ca1124404907110b61eec41a823884b3044408b882300a63e640cd8025004601ac3d98e57044a05c412c862b1b2a04ac8458d4908d2476c8e48d1484b3014c7cc819b048b15040d942258f66395c3db886d0a822e2c38583f508d21e7c84587211b2a2ff466741b395a212dc24e84a9147e2b2c7338ac0822f014c7cc8caf00463e640cd806b0f66395c08b8023033601ac3d98e5702e204ac6c48d3d2116472423491db1a11045e5c5846921163622088c111004a336a088cdcd00a6025c7cc8cb70133008c88687af0f761edc43687f1008230f462081911112138c6f840978a823e640cd8409248632dc10b84a9159d014e0298de100a6025c6b980990246038609d8224813335cc09c8cb8812f3f840298097043632e204bc053004a337465c8d93229e1ebc0968d470f76373c0408df51ffe052408992588103208c6f74053804a014c05f81b30102335c22480991ada053c070811702e230cc0148fd11e4e025c6a081111bc6038c11bc11d1a19045e08b8d6d19ae09241e7909b111206dc1298a6101ce08da070c117004a335c04c8d6d1b1a158c07088231bc6099c760935a81c303846c641178c56377c4118de2813302646ef804110463eac6f18d0d08f218ac2378a0e810306cc0128053017e3f84040811702e200a41228229267206dc58a91910521091608b81711ae23c9c106c1231a89045e106826881033f8408b8cdb1046337c3158080822f3f8412c84bf00ca112408b882304d609144048d750a8a149c0a78f2702f62972135cd551b2a0446088935a822f3f8408b825982e2) (q (ReplayFast.packedGroup 6 0x3b8c2df809102b2285c1224159942e3422048c24b00463b8c2df85bd0122158c0ac82111046443c6ca42118496008c77185bd0122158c8878d88841f0004317824b00460244771855b0ac616fc7fc92431b2a208c7fc8d8883e7398405383551db2150c81f871516d1074e000862f02e2092437181d3196e07cc65a8caf0082208c226841b1976160422582570b7e460c90141f38c5e32dc65788231976480c3918a9083a705c4000862f0dc609240e981f3000205c41e8862f034a095c214813d048907ce00080b3005603f40f381db8dc609241e8862f0046069404883d51dc6094c12a85630f6e16f43f888170536083c0ed812b06863bcc69541e78e8239848b88f311002408438b823f028d074e00087410e362b7a013ce61202a476c1998cd719b211a40138cce835b00946344187a5d633520b1d0150286335a0b0c14906a201f412983ea82b3443c92140278ac620e2004c3ed07c60c52000cfe1000200240138cbd02b2131c81c415981e21c2429f83f50f3e1cc43d18b9b173205640b18cae82b3044c0784055a3ea32ba013c0010012009c6dd84c702e240e402a40278002002407881591bca04b4013415981e21c2429f83f50f3e1cc43d182b326e6058479f8a1702b2058e226802b01fa06b40b18f7922d2033c3478b4e82c33cfc08b415986ee343208bcd3d025a3722033c21f1b1900668fa8dd2800300240008dad194214fc0858da300ce05c43858b8b00320684234868f022e340473490e1142d045e6d48a7d1afe1784127821680cf04ac09e8066821704fc0968067875a3402005c4931b3d00060048167000232e46348cbd0a7e039465d862b0b7e095c657844d00ce131c5f7800b0e162e2c00c84690656326453e866709ed002e263844d02ce31a422582570b7e18ac0b88249021631cc0938c7f02be4c2c896851f00161c845fe886910ba16fc31590710bca32dc64c81870c7d042e124816718d2398463f81170792019414c909b0fde042c417411781fa09248bb8149022e01f2033ccbb0b7e14fc65980f107ea044c0b38c691976112c07e8e61035a31fc0a4807d00ce1ef208bc7bd213621741bf85e682273cfc5ad40f18946398424c40e588aa32ba044cf3f18fd00060048167000237dc6298c4f19c2092c08b84d680ab04ac09e8d4b1cc2345a000c009000201c40b880550112344a02ac3f51b9e11346238c450a7e03f40d6816302d2015204bd1591ddd01c6095813d1a8e398468940559ef237ba000c097001214fc0b380e5089a044c0008cd719be18ac2df80550e162e2c00c84690d1e0cac6678a7d249e39a4870405582ce03c40b840018012025c07281130082113400080711642081479f8a1700f634345c58055003101ee01580fd267101c6020844d0966312c6f184c7171600645f7868f083237c42448f791cd100061258171025604f40ac862b0b7e095c225807100f600048868ee30f6e0dfc98741599a92398468a4153805a0962089c1670226050c0b8813f025a3cfc6758d49005603f4590820526710396072812f02e23cfc0b38a171b923424385824b14fa08941ea40f1825604f4078412f825604f469e8e611a1103960729258822704fc09680f1881a3322072c12d1e7e34f206cc24b07aa02be3db87af0fe221b43dd8dd1183a30840c84097812e02060408dce812f02bc00480d91046002429f82d1187e377c40c91e9012e058c01680f081b3059c6e688670e5a14fc1688453183e372440c80eb23d2058c2e78aaf1dd20d9a057c0090e5a14fc06c8823015e0fd41c18f9f149245a4382857f1bde092c23582170ab640f492140af89b202bc00440d990ce0c72057c867094501c612b862b048e1ef43e1885d0fe242141bf8298804f3cfc6a5400980a63f5c0048ca1015e00240298b99197a2e6c536800f196a2e640138085195d009e6598cbb18d2009c639812918fe2e6c5cc8280804f03f40158257196611ac5cd8caf2672096410e8c9900e2009c63f812f208a05c43de8709104e3ca42fc40af801232da042c03b01263c24914407181fa00ac98b8f3102ba056457b4009801201c407280531faa02bc68b8085024a352a042cc5118aa00ec0498d61244a056c00580ab010a0ef406c40af812602bc1088308815f150421e870723e6003c05783c102e1039603880091faa00ec04980e51e12114444d804721f24be40b0858f0ce63d8a038c00900e2014c21e800f0126373402390f908a242f444d8597057a3d4a038c0091faa4932004c053001e01c46d68df91bda314467082570012365c8a787af1ba61eec7ff90450292352c98b811324f501c60388c05180e054c6d18a6d1b4d054e6d38d9f008204fc680802b01fa21ac12c81f302e20e9c0978d2e80e301c40a985c90a821c1c9b9900b0762156c1648217193e11a42379245175d054e0e98153238e333c12181cd01fa00ac66b846b174e2e9413d8cd500b60e9c020886a82a7471c0f38ddd1b1e453c3d787bb1ffe05240a98c3b186e4c5c140c05b0931079e12b81e7050236346a0914f1c2e4112140c46b04f6090c10f427b842e156c52c84a283cf079c9498c3323b604fc5d941e783ce30bc6c6914f00b61ebc3dd8fff02924c5c24c41e7827e11ac13d83ab1b1233fc020805b03cd09ee12182170ab6050c52c817080e3003c13d8df119b6) (ReplayFast.packedGroup 6 0x3ffc01b83a510161e9c4518859103e1614857860d0c220e142e086a08013000431380e9001202041ea80910007000c68940918f66395c845821f199d002606780010c4e00ac07e80d926723864777846b0122113400440d999aa036404840e98286033e6f08de319ae3634045c56313d9020e411863b1ba5004e00980638126059c023c025001e373485e90f9008e226c1379024802732dc00080130c9a018c041808b048e05c46e68e6d1112448c3e780e922b249f2045c0830102004c031802d0002193410b855b0425020e00980630002193407e802d01de0712031c001249a189c99380fd00563734020804d87aa1edc3f8805d040a0a5c66d82571be1004e0078def0496004c66d8b430421004e0098dcd0002003c329862707ca03f42278041005a3eec777805d040a0f543db87f105360f2425182dd169e079406787050d1e14fc0264013801e37340138013010226f410b40278336090c6c9401381fa00ac22780410002003c32982bb1f760174777823320920cf419780130a7e0792009c04d06fa033a004c19b00c6085c2b18d8e800303dc01380010026113410580271fae000400480270026368c0858ca080b714b40dc400981ee009c0008013089a082c0138fd7004e0004009805b001101fe8e38cb680b7009c0b3802d000203dc020844d09661d0402d8f81045240849b8405b801e1d040ea874121ba39b445381b7016241e40f08083028e0f1c1544009800201fc07b8027002611340b384f70012333c634824319ae11ac31682170ab604ba004c0f70002009c009807f02be022c3168013089a3bbc659846b1732163c27b8489008212cc078800900b62d6c01580fd1ef24ce41a585a707320df4999408b80fe095c22580f70002009c007801302ce057c2268eef0b1e160427b84890c5a0104259874101e2022c6178d8d0012090c8a78ab50f6e2a8443691590c220bec1e2874f263238b456e408b80fe03dc01380010026113477785810082004c316844d096614cc235802304ae112c86e805b01161edc3d987b510da395c41f860d0826108c2ad8c5d09c9057e65b843701e101fe01380f70002004c7eb8041089a12cc105800f197637c46f180f1001e312c03f81ca825f17e41be8ac081ef367c0008027002603dc6dd81711f32059c0af812f18d1057e0008027002603dc6dd817107a23e640af862d04ae0694657416387a227c414c82471931057e0078dd081ef009c000801301ee045c0af906901e1045e08b8cae81ef3f5c013408ba29e019a044c4c3011232d2013cfe1004e022c6808163194236a46038c05027e368c0d6824f01ee35fa0d6c0271942022c680846f1b4e06b46bf8229005a08e20d6cd0108de32842f082168117009c6508da90002058c0d6802701fa00ac9758da900020734958808b0056073c6d38d7f04b2367a045cc07180a093c0458d7e839b36a43a08da30dc207cc0f84163804e32846d4800102e209443718163035b18a40b0c1611b4d058e65080231b4e3b8c2df81619b5602ee4118d9e810311ac57240279fc2000401380bb01023a8205dc0271972311c622800102c2344c0b181710006090c6c980bb01ef067c50b40bb9a2604fc6f0400382e211bc9758cdd00460f5410b87b70f5e1ecc3f887bb0f8e373c6f788231bea095c7ff8e31052e05240018039040a03dc05d80f3142e0b348a34163a5d633741e881a504ae05ba0b0c027005603f465c8091a5d633746e78def04b2208c99c8d931bea08148e14027812206b4013816100024bac66481cd174e2e9466a8163033e493a0b1c46f25d62e9c5d2824b0c5e333c2b191c9065620ac4128a170842108c2de85bf0a4220cc2668f3f06a23bd41f58cdf0bd644b466c81491e9e208c296850907da10243a48b3282c3009c04881ad02e24bac089c13d1991009e04881ad022638d407e802b049600049758ba7004e4ac404592eb01fa073c66740278496335c01380dc82270244000817101fa00ac0d692eb0226079c0958cca8227335c0b180dd825a332a048c00103a6024406e811318e62e6c5cc8161193200b40db8caf1112067c0748cb704b208a427b8ee103ba109c2188433034649dc279419f899a48cc1a892ad221e07ac2e8819f03050586237862f065632dc2df8cbb02b3208c657411398e611bc3178741196611e42998b490226150a06ec091000200ac07e81d302b24ac45cd8b9900ee18bc045819b193232dc65793391046081465d8467000a03720acc0fd00562e6c5cc862f0e8232cc370846b0a6607cc63f84c309ca210441e85211cae422c64c8ff901c6156c2f18cba8123074c0008091043a1b84108824b07aa05640b08a170321087e3d787bb0f6e21b43f8821e83231ebc3dd87b710da1fc45d68bb1032209120b0c24b07aa1ebc3dd8041229a3cfc1608419088a10cc0b04159844a056412583d51b120bcc057422584960f543d98e57241e422a10ec00101221b840e98211000218bc12580fd039e0f543d787bb0f6e21b43f8821d0ab63fe410fcbf117ea3cf40c88d94843b03f401592b10496085c027849708d212c429e91e7091a29320e7c3d50f66395c3db87dd0056422c23481ce8423092c6188c2d07aa377c3db87af0fe221b43dd81911bc6083e4118dc88123074c000862f041e02420b0c4cd02c23bd2048c24b0046))))) (q (q (q (ReplayFast.packedGroup 6 0x5c2004c003000e0004004801b0086099400440438012000c00380010086006e00d91c70c9e0064000802d003643a412c81a3045201ec9118f1e80370144044864d0a82006a021c0090082000c003800100a2003c411844f011212cc2a080431e222e2c1fa870b01c62c440ef8ede8087208c0078def02e2208c21a882310ce0262004ccd50002000c0038dcd238e08a401680510012091c1258f1f02e2311c16e819f24a5002602180031b9a471c00483d48087000c0038dcd238e3e64000804d0086061a026c5cf238e08a40168051048e092c7358f1f02e2311c13a827105ae0352021c0010006373431d85cf045206dc01680431e223d9430b8f1f2196374c11f838f1435010e0018dcd238e373c00181710002001c6e6863b058601440218415099a308c135404382e20f0405981db1ba5006e21e85c91cda1c1c0ba87cf04fa15cc2b583111e3613ca00cc54103422e2c1fa870b09ee3bbc22d8399073a168c2c4869d1cea1e72001c0070002014400180930076059c76e80c900323c2485e808508a209bc044864d038e010c70a85410e0e132c1fd801a80330064013c0ff000d006e39f879d067a017a00cc0030192024c003800100a2006478490bd010a114413780891e16010c2a083fb1e2e495200cc01900060324049800700020144013801b209616ac504805f1846385200dc0030032009c0008171048e014461181671b96024c026804f020603ec00d404f9faa05c400380931fba48941e0404d800219040b3804d258e024c01d8edd02ce19040b28fd5019201445048a5b1c2a056c5e48125176501360b380930002017c11885af01b606c483584a4804f018c0014019a5d6000e02780070002013400180270031016e02f8a4f1711009e7cc8641197a31a465d82570c4e32bc8fa8083196a05c40b187ed106620d402d40199f3232ec64c80010c4e193c0138cb90a8205f423784a9096231cc07e8a3c800700040268007009e000c00c91f5010605c406c80710225020e389904b0b5615b42ce807b24fa3bbc7348b4c80e347d43208f990c4e03640b8824707aa1edc3f8926104ae058c09e8d1680333354000804d000e013c0018641003205c46dd80cf189a30ec62a811517ed0066000804d000e013c00186410c4e36240388019044e095c6e8407188b2071c09584cd1a79000e7cc80270002193c31383d50f6e1484041800300e2337466f8ccf0b7e466a001cf99004e0f54313835f03422e2c77784690b4a024403d800280e301047cc802707aa0004327854100a205c4074844d098e3bf4038841917de087c2448f7901b903a600080d901d2037410f40e99f32344c088925081bb1ecc72b91c903210366020802b01fa21ac03d90350b4a0b0493e408381060f52067cdbb08b20552026c04f000e000431380890c9a0134057cf99196d01363838541087a47cc6e68041015e01340b840af887a1c1c2a0904b14d62e2c1fa840b149613241ce847d16960304015801c809b091c92a802b01fa0132027c007015e000441180890a82003c7cc86271bde009c921804f196d02be003800f1b9e3e6465780af044a3622057cf99001e009c07e81cf1b11009e0cd80271971028e042804680cf092c009806a80b340fc22e80cc800f3f8400080070e8202240288067004a024c01d8fd5014631cc5cd8cb3019217240a081711412385402c800d047a0d445ad40a3801e01448e3809302ce02143a081650e823b642a18dd113aa288c12187231b1d019e00080070e82022405191c700ce000405780068147019c63480071966033c0078cbb04ae32640008741011214cc06c8caf012e31fc0518cb5089a3bbc2d2807b16b503660078cbb02e203c41008cb48147028c82240cf800202be3a0808902b2193a033c001000e1d0404480af238e02bc0078001000e189c0338de319ae36340ec82571b92045410282271bba01ec0b88f3f142e3432033c0af001e033c123824302e2362404b8066819f02bc00780cf19aa496404b80dc819f02bc0078001000e189c07480cf01b201ec0078097025a04fc67540d987aa1edc3f88627040a036414b40cf819e05c2074c00f1b12374408a81171b963cfc0784097a0d20e1c18f815d0862025a06cc00f04a6095c18f8194819f0f543db87f1021e095c0b140af8002001c3a080890c9e208c6e48001000e1d04044864f1046373c0008627000e1d04044864f015e208c66a824b0dc204fc324855b1a120f947fc81db02e102be00080070e82022432788231b92009c00080070e82022432788230c4e373c370818f0c910226329800f0ca1004e3db816b0f5d001e00080510026001c01280850c82374a003c0130002189c0038cbd196631a4320863b08d6019465c8cbb0b7e112c1958c99005a08a40578249036e05c489481e118e6156c5ed8825100e418c04440af8002190465c863b195e00043138cb308d632ec2df832b193208a4016825901fa31cc31f888a800f004c00380af0496471c10d8de0815f001c00991c7015e37841088cd6815f004c003802d0452008c1ea87b31cae11ac31f841281073354004c0af1b9d001e0098001000e090c01386411b2d001e00080130106189c0c280090c82001c6f28c5319c237e46cb844b04ae470c23583d5042e082410387b70f5e1ed42af87f110da1eec41f82991c62) (ReplayFast.packedGroup 6 0x190c5ef8be3005608bc6b38041267221ac07c80610137044418a4097811600c46488d6d1aaa35cc7f890a4812330b46188da300ce3782008c3f10056027c00880911e2d024e418908a8117010c02dc0011fbe024a021c031008633d46b6813f1921010e000808b008609fc0fd805b013e2ecc15b810b1a25016e13f81fb0116010c0188097013611b404f805b0c864aa40b88479049a0b3c11692b7154d016e24c82b7188e016a04dc0310086022c04d80d7a55247e204dc2b71bc1025e5fb809f02160542045c043000201545cc8b9b00b631cc0a0817080872d1c018c04309b2026c04b80dd1aaa00c46ad808b018a35cc3d78d6723ea1eec6b78fff02923c3406b403197be2f8c26c809b1ace0104015822f10d64ce407c8061062a03f46b9843d0c8600c207ecbdf17c6112c03285bf049e158c85287b70f5e148440385e5097a18a46bb80fd1ade40c483a8d2281bb000404b8fdf0085025e6b880430002024e04f81d08087040c26c809b008609dc08a800104ae1bec5f08bdd19ea019c6b980c508de085c3db8d670ab617248fa87f1209605fc095806f1aed010e08184d9013609fc0fd804319ea2ecc04f80930c86043c6844093856e344a021c27f03f6040c049843d0c86010c6b38031812e47d40188d768087190c1178603013e4a147148a4f028a010c06e4093824e09fc0fd810309b2026c0498d7302b7093c2378a828127024c0acc2b71b9d024e02080930086285a093ccff0206136404d81590c8609fc0fd8bf71aaa21ec0b88d890086049c69541599aaa054615b8d928207040c0008d708207040c0a882f109b2026c0a38d70820705440ac8d710e26027c1f88dbb224a056c0d481030f4a39ec2f6415b9d9239ec825415989b2026c0a38a1719f1054626c92570135051e15b8dee824b27f402a40d199fe047469540af829e350a04cc14b1a79021607a809880ab32cc04e8055010a32dc0c280a121d232ba042cc99030a32840508cb718d203440578fff00f61f0465c87d9087a32bc02091f51f5232d4079852f248e064c65e83cf010a05c2068cc9918e63284301846f023a04bc63f8cb9002e04cc0b8405580aa32dc063c0ef195d015604e8cb700aa31a2057c149029602ba02ac055005608bc5cc8b9b030a04946578041267221ac03080f9062a0f848e8834b04c206fc11d80d1073233942168439018e1bfc27790570a910496015822f17322e6c6578041267221ac03080f9062a049409ec35722e104960c28d6280ab0494321843d012e32f402a8030824b31cc64c844b1972472441287bb023a31fc09981711dea46e48364003808200b444488a71cda02941de80b101aa000a057cf0d18fd02ae1a88ef520da45341cd83990772097c0558f9a813b02bc04d81251ada3724000809d0cc10496659809b815e04946488d67227e026c6ad8cf501e211bc0148d55025e3b5c6b9412f8c5605f204dc09b0cc104ae0b88d5b0c4e19046bb89f1238e3552092cf99015e2e6c5cc8001195e010c63f8fdf18e6049c02d8170815f377c0578d70822f01048e641158002356a06ac1b704ba3c7a056c0ad01a904461309297076a0ac2030c1bb00c1043e1bd8043001a0512085cf9520210426121914d1a5903fe0148bb681fb113420d83f9083103ee7a48a2709d903be0168259250208840db8f1f01de038a07bd1d1052243b2078c02904b208a40db8f210212038e198829080c3163c12f820280b70fc4117809f01c5010e03080fb045e027c02d8043035e163c5c040ef844200b40848f1e81d30884016927520be3c7a071c2af24d62e02008c09f07e24cc407e816922fe004413940dd899a0d1a06dc26118910246048854281ab035454f40d995d2060a06aca7b1565033e1e781a4812302443848645087648d2064c4eb1e9102ee321806e816710f404b40a38ba63fe43e4919c81330b3c51b40978e0e19148f140938d5a0632048d007181a1c241cc4087a21e10e486740858b92021a041c351014e46cc5f58f8c802f43742e4831f06a208f400b81bb037e09f48f7830d05f60f0c5aa902d08561c3c93c85fe80f741c47608ffe80e30b74180834480d706dc4f781ec80c70b7457a8e5f20ea2f2c5d1831480a702242a3819c809f46dc23c404d8c56309c12b88650fe63da2023c7410c76014a00cc44d26b9002681084a4800f004c0a84003805a477402b4001800e059c049800100a2028c0018d9e800f3f840018001000e006400480470106003c60380ce808f000c00480191b46003c6508d9f025a025c69740198012001c00180471b3e000441180190c9d011e0018da31b52328466880071b3e11ac4118dab089616fc0238d7f045201ec26e40479b521784127802789b6422a004c003000e00240b88ca11b3e050c6d1800f1b56471c8fa82151b4900260018ca10006000400380090176193a004c023000636a4128806b0f6e148400081710286368c313863b0a8236ac2df85e50ab617846bf802d04523d546cf825900f6488a003cda7000700240038f990006000402391c7009a193c0138019195d009e00380010006011c8e3804d0c9e1504114802d004e222412c807b01f6488c021859d0641009e0048026809b011c00480071f320562023c007015e00260048003004a024c0b391c7008d010e0208eef24fa0e047d1401b848e)) (q (ReplayFast.packedGroup 6 0x4e4010812309b2006c5cd8b9918fe00ac0538beb195e010422b8071814e433c18f9069037601c2026c01b004e01dc00f8055009a086401580a717d6029c6028c0306a2433c18f9069181607f4038c67100b1013603b801f004749b402a401f804e02d200dc01b13fa007c6f081230036007c0704021827605c200dc01f00ee008c26c805524ce008403b802309b2015400f804d24d23c340a48fff0f7a1ec41ea80870035013601080770046136402a811f003e351c78680a702923ffc3de87b107aa042400d4037814e05cc13e830f05c1008e00f80df1971007e03b801f00d202ac00f80210046013401b406781ea11bc04d4037810204bc01b8d8c809b008c00f8021185e30cc01b8d8d00f6052c0a78dc91bbe040c6a040379bbe025c6e44023803e00842358123025e008c23c802108d604bc091804d003e18ac12b80270062180c03b8171006e3c9c675806701162bb432680971a79019e07a846b148e19340a98d3c806f3c9c0684023809a01dc0b8802300e24a4c03540239e4e34aa00fc0210c5616fc12b844b00ee007c26c8055004609b44f6824b1642033c77180790f6e158406d8bfd0fe2447436091f110a5007e013807700ce00dc00f8054806f019c0108257004e00c43018077006e26e463980f5014500de0138023027e00da033c02700ee019c02a80230121019e010846b009a048c0978171016631fc5e18bc70046019a059c139010e3262010c02100d201dc0558021004e06cc6d140af814e013c8d3849505aa0c547cb81b504b902ae26c81248043009c01889b9194202fc013844b1b5200846d180310c0600ac0558d9f1b4e36a4874844d1dde3b848eb8d7f0b4e17841278217095e2892055c02b180e301403b811f1a5e029c60191711e1a0d5c52b8da723fa3e5c7fa9034804300846d38d7f21d2367a051c4d908da11e404dc9e3135a022e957827d06160bec082401f9a1a007c048407990de21b43f9909d00f101f6091813918fd012e0a580ae801b0d448678439212208f400680a7219e3cec1aa8351087213541308be7236608f4189909e808714e429a8de4804f010c013808b0272012c0778dc901de009c0458031184649b40db827f03f6088401680a3162a03da025c02d04423c7c0db802700d200c403b8dcd0082370406a80e2808702ac0258027011600c403e80bb027200ac117827f03f6378461985c90c86010c04d8dc880fb012c01380ab0166112c0788021004e022c85287b31cae09fc0fd804b1866422c6e484a9015201f4081c0191bb903c601390a50f66395c225802123b1037e09c8de0817704c44e340b3804e124404540ab8096009c245808a80fb022c0a78027089616fc852824f0ac61edc3d782170a421eec419849700fa1794304850a8097022c013827f006201dc30181fb01be03c4025843d0b9202cc8fa80430a9202ac05d84cd1e1a295c83a8fb523fa3a8c25240bb88e2190c037811f1a9502ae05981311a2202ec68b404b804e022c02580e9004e022c06f804b0262344c01380310b7e429412785630f6e085c290846f0bd22ecc36d80ab1a4903f66f78d112486093c07e404b8c06009c04580df01e209fc0fd80690062040c238810b1a8e2f24020822f005621ac2df90a5049e158c02593390f6e03e429083150bca09843148d4b19ca358a085c027023e022a081c0270116047c6a3815b19d503f6237821681e3373411780f11b9e10f42e480b30c86010c3df85fb0bfa374c0ab81710ab63afc8c6824d07a6085c2588a3881e3093c2b1821708de342408f8d3d01d3300c93640df804e022c6c88d89200208bc025804117ee09fc0fd802b10d64ce407c8315023e04f469540c7a52a22142f6408b804e01a403b8005006235c40778d66804f022c8478026811732dc0638027a376022c03b800500aa326423580df004e32e4321802b045e2e6c13f81fb0b92010c657809b80824ce443580f90135009e0138123097a31fc09d90cf02e1037e03b8055000a024e09a8c72811746ec65b4031800200c40c2807701d201a40458004806300c40c2807701d201a400280931cda098412f88a701e20d4404f91c704fe07ec01682211b9a2c5402088891e260bdc06f921a81e301a426c849881d30004018818500ee386c03f8004812700040c28077013a01a400280930edd00c600091bb030a01dc002803100ca000404f80e9196a027465c852708d616fc21286e10dd232f40b89201196d03a60008093028d037612b85bf0c562ff42f39151053242d475b8bb881b716fc8f540a3814615a47fc4031830a01dc7f0803080d746ec0354017a246005a06ac03301a9025e0a680f0808f003c0234061860e099a025c04b00c100f613f803c808706ec82340398596062a018c04300720014018809380020adc94091c71b9d00c60fd80050062022e19d80008063000404f8dcd089a01042598030807300e4021c27f000100e60fd8005195e113402084b30002027c08b803185ee00b401880e8806f344c6808bad1762019a018c0db06a5009e22580650b7e024a010c46b0b7e093c2b18026800b00c4021808b1aaa2f845ee8d6d1922008404b8d5b0142095c121914f0f6e1ebc3f887dd0f7638c47ff8005007200dc6b3802b1dc208148e18295039218b41d283190f4e207c0a183dc812f022c02180971ae2) (q (ReplayFast.packedGroup 6 0x2bc7c58031020241cc5f5903f01964d2c75784050afa408428c9231015900c613f8e9d052602b2017cf0502da134c83a8453014e00ac396863b03ea10b430d8621168207fc0578f8b02021acc81f8862805342446e680279e0a05b4269907508a6029c0158041104612cc22b81bb062a0404839903f044611da011c01900120be200cc0090016001413f80770a8a008c01380190052374c1eb90890856397c13c907514ae41ac74e92f323fa2ca459684a7148100a684880a70056011c03a842b1cbe09e483a8a572526013c8fe8f9707ce0172013c0a70056010422b80271cbe09e483a811900ea295c02791fd046a10b48a540278082029c01584d509560162011c0090a8a002c053800504fe01dc05080230086009c4118dd307ae27fc2028b5d17d627dc1568406804f09fc0298089007a18bc6f740238012110c002827f00ee02840058741008e00f46f38dcd00a2151403b852f029e26ec52b804108ae113c25980a7005609fc0fc8d8303760f9c02c89c9032e19c4013401f81a641cc8c74009801644fc0118dcf00ee001400f8023001200a413f80a1005e374c072862f07ae092c13687b70fe20a6c102805e805303ac40c80ed005100be03b801f0012008c005800501e603e40148099005e14e46e9402f9ba60f5c0c987d70f6209b46574029903205e41e183bf1e390026011801f000a09fc03b80a1001600ac0538f0d212205b46e7802f0a4a14e401480cd0196046c757800880533c342639075014e00a46e9402fa2e23c34053802b04fe00bc06680cb0236408411f87171ba6030c68e8a76805f3c340b684c720ea029c13f81010052101c0178c23075100be13f80891be60f5c3178a00805304042638453005614ec08d80eb1dfa367427880d31d463e5c381825d036a0b9a011c01f000a002c4118def04fe01dc050802308a601042598823005214e46f980eb091200c47d4402388a60104259802b004600bc02b40318a4a01dc0758819090a05e418183c307720efc01892ef095212d4019916922b61e146ce80bd02e100ce396879d01922842018c4c708a610b42e680fa8053010413f8077014200a47d4402f898e029c786907501960a0c0b68af68053208c13f80770142000c07c80230052022465b824b1be618bc4ec402980ee1d0429d88190e5a05e451183b9077e27fc4f983cf0c45009e4f2828713fd008e08080f908a601042598823098e00ac0538f0d20ea115c96d831503d2164c63e81bd02ee121406c401f8016008c002827f00ee028426c80b7003e14bc6e54023800a09fc03b80a109b2002c02088230046007c2978de680473c348b889e714ae0efc18780f900c2078c119401f80ee05ec0258005000626ec2a48741007a1d0403b804b02f626ec3c8878b0f2e1dfc4e089c3136a271433c83cf0796139a00cc52f0a6a3772005c0190016007c41181351b91007e00581351bbd002e00580291546002e005801980323442005c13101c9001600180051b56002c002d1bb0009006e4118d3c800b001400d80031975006e0728005800600140b740179a2a04746a44005800a000c0b08f8f000637c40778dd0800b005c002801b08e2208c08f8d3c8037000c93840178006005c79e910701fa11bc00cc8231a11005e68a815b1b29001609c800300ee001409c80e9000d004e6018170800f083c6ef400583f631346ca8de3220e3c342668df11ba211a483a91e700320602001c0770c0600c40138017000e027403480050006004c00d802d018a1ebc3dd8e31006a172473681b71f5e022c02e4003802e01dc003809d00d200140138031002601a4301807717be2f8c05080031acd004e00b8007013a009c0188d5b17c22f746b980130189001e00380291dae001c00f84d9002e009c01886031ab6008c67a8d7308da18ac23c81291a463c9c0b881f71582193404b8d66804700c40138017003e356c67a8d731aaa11b40974007802e01dc002801f004e00c430181b7000e172473691191f5e27bc045827d06220bf401690ec800f005c00f8027006233d46488d5b17c22f740038d72803f007c9888031002e2f8c5ef801f005e006c013844b0c06019403b8d7308d604bc6aa806b02e21f7c26184bf1a4635bc01b91a0803f005c03b80050066009c0188603036e007c4538e6d13de2f8c05083bd01623d7c7cb80d51ec1007e00b8077000a006c018844b00ca007c69184c3025a325c3ef8c8d232208a464a401f836e00cc053808706de00d400f8889191d007e26c844b00ca1bec71887bd0f8621743f8886d0286359406e85bf1de1006e00b80270062356a00bc017003e008c00d805500d2019a00dc2371a81005e02a806900ce006c0268257003e008c01380310c0601dc00b84791a1a02040b880f51ece36341208a9d011628ea02ac01f004601dc02a811f026233ac00f807700aa008c00d80270062180c03b80171a49019e00f80770249013600f8077009a015401381ee809b008c01380be803f013400f82570046009c018807709b211e430180a100ce04e4639401f803e01362e2801a8047006c988801b0046437403d804d00ee01e402a811f004e00c40508d4117924a44825802b0c4e024469585d30f924482048c2571c8a08147708d3c80f7006c013860300ee01ec011c07700f2008a03dc5c906a20c7c0c4906880f3) (ReplayFast.packedGroup 5 0xc0108c69002600046668017023e332a00bc003002600040108c691806000c00b8ccc8043000c01089fd19ad008600180130002333401081a702e100860018013000209a200bc1311991004e00191bb18d2005c09c8003237631a400b8cd70262047c09b8cc90026332a00bc003199a027c0118ce1004233740078017004a0fc495487131b7630348929169018500960018ce1004233740b88003195231a400b802500de190c66d402580062e9c13181128043000c0104023800648ec666402181fe0adc634401b830a01a46b1811f1a8a000c5e48ccb001e2a2400240198006001200bc003001e0012008c003011e00ec76e8004801b3d6c20c4005800a46ec0054005800a31a466b8017000a31a466b800b001a337415b8008801b00640028c69001600440068cd724b231a2008c00519ae002c5d28ba70022496200cc00518d2332c0968cd68017001466b800b199204d40008ccc8017001466b846b001633445d28ba719be0004666801919964c4466e812f199e04ec0b88f370856018a00cc00519ae00040918ccc802f04fc664400b800a335c6348001001304e46664005812a0004002800910be0092004c0091ada02ec6594009996630cc617800b0076115c893800902e1002e0058d6c800b00040028024801306ec0414005802e0024002885f0125005e09c80098012001409f8cf4800b001400b813926222e6c015803b21422824041807c802f0014015803b262232445ef8be3025a348c053845717d601c2002c02500420014004c85f1921001689381708007000c0048005002e016c68a40178006002400b8005000232a465d80d71be1005e00b80010009005e00b80ff0009005e0048005000637d465d82b700010026007800500023f8c002800101ca00140a3882302b1001600180051aea00149314007899a070a002c0050032005c00380032622002200bc007002e006600285c50032001c001806c8033001c0018073000e001400180770032006c84884cd1f8a41d401580a7086631340b8832506aa2fac2398f970cea2c8c94a401b800632ec0988d14803313340e38004800f003c002c0050006001c6f1801b0041001e00c913f0006001400381710266345200cc003000a001c0398170800f001400c8007227e005e0018016803700140018de30036048c6a4401b800600146f18f270006001401f4019800a000c00380099a92047c65d40079806000c0028d15000604c47938cba800b00240028019000e048c00d4019800a00241068dde801702a46594005801600ac004800504fe01dc053801908a6134c0118f05212241d40b68027005200bc021854b1dfa)))) (q (q (ReplayFast.packedGroup 4 0x2401d8003036e006a00ec13b1b19001e00380158032002e0068008800f002421f80090076000c0c28015005611d423990a125d610f409b8b9b0b8e3d740058006802b0d7c0e08003171a002404a8137003a0d7c0c28c7319420b3c04283cf002a2a9200ec35f08220904650401b803a117c08640038012000c006c00f25d5002e2288cae800b4bac0044003800a000c0058009002e4bac63980950002324409a8013064a32ca005c009012a000400b8003192205c400292d2800700240018005012a000469240038006002404a800b00124bac006809500020c9400d8d22801b001400b8009012a00040838012800b002497580050042005c04a8001001a2f8c00f8d62801b00249758017004200140068b9b18fe007c0908170803f17248f28038801b002497580210035001600492eb0042005c04a8001000a2f8c00d8b9a800b000c00492eb0056001411585c9007600740dd81b7037e10f404a80d320e642848f380011eea0c548e7825b003e2d3427884f5011a152415e817f001a3732010c003001200ec0158457014e41cc00292eb099a49041928fc5036e0b9a00bc00910be4baa009c0131922285c67a4013802631fc08e8c728027285c08f8cea8013004c0008021002e000c66b800918d1005e0018013000233340108c6924da) (ReplayFast.packedGroup 3 0xb7496581d7002e0e743cb839e801f001c0b88185002200ac004803b012a000c975800f00321c4c00e82dd15ea0e6c1ce83b5080e3b940eb8797002d007600d8c0704862fda00dc00f003210f423984752142171c06381d705a6005c2a4879726a602e42bd82d9159a2c8a00bc43d08e611d485085c705a6075c063871309e610c478d8c9f1646022406080a507360e741da80e707de3e1a008c009000611a4003817125d6085c007855b20960062003c00700120044975801713fa04dc03f4017802e04dc64c40118012001c00d8d8d0272004464c401b80360d7c004803b036e115c97580450331006e003801d005a)) (q (ReplayFast.packedGroup 2 0x3242003c003000e0452009c00706c50026414800880231144004400fa1f20022006c22b0011002e0018d7700030004003c0950011000e004800b003210fc004818525d6002c0018019000e05c41788012800700240038171030a003c0068009007600ac00180950032393c5cd92eb00361c4c23984752142) (q (ReplayFast.packedGroup 1 0x35c4008800317c6171400680070df6002c3138641001e03143db87f103560024129829902aa004a006c001002d002e0248707001a01bc00540178006) (ReplayFast.packedGroup 0 0x15000a00040018d670006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32163 : (runProg 6 (evenMask 217) (s32163,get4 s32163 0) p32163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h68 h78 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4855 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,(R Z6457 u35 35),Z1654,Z1654⟩,(R Z2805 u86 86)⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1202,Z5338,Z1202,Z1202⟩,⟨(R (R Z2169 u98 98) u108 108),Z6926,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z605 68),Z4280,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1382 91),Z5618,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,(R (R Z7230 u40 40) u104 104),Z2398,Z2398⟩,Z3195⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨(R u14 Z1517 14),Z5894,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2594,Z7506,Z2594,Z2594⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1027 68),(R Z4887 u8 8),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1880 37),(R (R (R Z6571 u35 35) u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2856⟩,⟨⟨(R Z403 u104 104),Z3884,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1234,(R Z5427 u86 86),Z1234,Z1234⟩,⟨(R u44 Z2230 44),(R (R Z6974 u40 40) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u14 Z674 14),(R Z4368 u86 86),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u27 Z1399 27),Z5704,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,Z7296,Z2433,Z2433⟩,Z3211⟩,⟨⟨Z820,Z4712,Z820,Z820⟩,⟨(R u27 Z1554 27),Z6092,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2677,(R Z7657 u35 35),Z2677,Z2677⟩,Z3315⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3747,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1106,Z5005,Z1106,Z1106⟩,⟨(R u101 Z1941 101),(R (R (R Z6615 u40 40) u52 52) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2896⟩,⟨⟨Z495,(R Z4032 u8 8),Z495,Z495⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5477 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2281 37),(R Z7023 u52 52),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u14 Z690 14),Z4452,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1446,Z5789,Z1446,Z1446⟩,⟨Z2477,(R (R Z7371 u40 40) u104 104),Z2477,Z2477⟩,Z3264⟩,⟨⟨Z883,(R Z4781 u8 8),Z883,Z883⟩,⟨(R u91 Z1592 91),(R Z6257 u35 35),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2714 37),(R (R Z7710 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3386⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3814,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u85 Z1176 85),(R Z5218 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2102 121),Z6688,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1352,(R Z5505 u86 86),Z1352,Z1352⟩,⟨(R u14 Z2345 14),(R (R Z7151 u40 40) u104 104),(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3172⟩,⟨⟨Z755,Z4540,Z755,Z755⟩,⟨Z1501,Z5820,Z1501,Z1501⟩,⟨(R u34 Z2558 34),Z7438,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3280⟩,⟨⟨(R Z932 u86 86),(R Z4814 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1634,(R (R Z6319 u40 40) u104 104),Z1634,Z1634⟩,⟨Z2771,(R (R Z7805 u40 40) u104 104),Z2771,Z2771⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z4869 u8 8),Z1000,Z1000⟩,⟨Z1658,Z6469,Z1658,Z1658⟩,Z2815⟩,⟨⟨(R Z349 u69 69),Z3866,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1208,Z5385,Z1208,Z1208⟩,⟨Z2214,Z6932,Z2214,Z2214⟩,(R u57 Z2956 57)⟩,⟨⟨(R u14 Z621 14),Z4308,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1387 91),Z5649,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R (R (R Z7257 u35 35) u40 40) u104 104),Z2406,Z2406⟩,Z3199⟩,⟨⟨(R u14 Z780 14),Z4660,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1522,(R (R Z5922 u40 40) u104 104),Z1522,Z1522⟩,⟨Z2623,(R (R (R Z7531 u35 35) u40 40) u104 104),Z2623,Z2623⟩,Z3303⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1031 68),(R Z4896 u8 8),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1890 101),(R (R Z6588 u35 35) u52 52),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2861⟩,⟨⟨(R u65 Z441 65),(R Z3976 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1245,(R Z5436 u86 86),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6984 u40 40) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u14 Z678 14),Z4388,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u27 Z1403 27),Z5725,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,Z7304,Z2438,Z2438⟩,Z3239⟩,⟨⟨(R Z824 u78 78),Z4728,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u27 Z1564 27),Z6185,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2684,(R (R Z7664 u40 40) u104 104),Z2684,Z2684⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1110,Z5026,Z1110,Z1110⟩,⟨(R u37 Z1973 37),(R (R Z6621 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2906 u104 104)⟩,⟨⟨Z505,(R Z4048 u8 8),Z505,Z505⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5481 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z7045 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z724,Z4468,Z724,Z724⟩,⟨Z1470,Z5798,Z1470,Z1470⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7375 u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3268⟩,⟨⟨Z904,(R Z4792 u8 8),Z904,Z904⟩,⟨Z1606,(R (R Z6264 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3437⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,⟨Z1181,Z5282,Z1181,Z1181⟩,⟨Z2117,(R (R Z6893 u40 40) u104 104),Z2117,Z2117⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),Z4220,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1356,Z5530,Z1356,Z1356⟩,⟨Z2367,(R Z7179 u35 35),Z2367,Z2367⟩,Z3178⟩,⟨⟨Z760,Z4592,Z760,Z760⟩,⟨Z1505,Z5848,Z1505,Z1505⟩,⟨Z2571,(R Z7455 u35 35),Z2571,Z2571⟩,Z3284⟩,⟨⟨Z936,(R Z4826 u8 8),Z936,Z936⟩,⟨Z1641,Z6332,Z1641,Z1641⟩,⟨(R Z2778 u38 38),(R (R Z7809 u40 40) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z4873 u8 8),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6488,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2831⟩,⟨⟨Z381,Z3875,Z381,Z381⟩,⟨Z1216,Z5389,Z1216,Z1216⟩,⟨(R Z2221 u108 108),(R (R Z6938 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z660,(R Z4328 u86 86),Z660,Z660⟩,⟨(R u91 Z1391 91),Z5676,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2418,Z2418⟩,Z3203⟩,⟨⟨Z796,Z4680,Z796,Z796⟩,⟨Z1539,Z6040,Z1539,Z1539⟩,⟨Z2632,(R (R (R Z7542 u40 40) u52 52) u104 104),Z2632,Z2632⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u68 Z1035 68),(R Z4901 u8 8),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1895 101),(R (R Z6607 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2881 u52 52)⟩,⟨⟨Z455,(R Z3996 u8 8),Z455,Z455⟩,⟨(R Z1249 u86 86),(R Z5452 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7003 u35 35),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3089⟩,⟨⟨(R u14 Z682 14),Z4412,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u91 Z1423 91),Z5737,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z7337,Z2445,Z2445⟩,Z3247⟩,⟨⟨Z828,(R (R Z4769 u8 8) u86 86),Z828,Z828⟩,⟨(R u27 Z1571 27),(R (R Z6203 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2694 u100 100),Z7676,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3784,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1115,Z5039,Z1115,Z1115⟩,⟨(R u101 Z1997 101),(R (R Z6626 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2910 u104 104)⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨Z1329,(R Z5490 u86 86),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z7110 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z739,Z4504,Z739,Z739⟩,⟨(R u85 Z1481 85),Z5808,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2516 121),Z7385,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3272⟩,⟨⟨Z911,(R (R Z4804 u8 8) u86 86),Z911,Z911⟩,⟨Z1621,(R Z6277 u52 52),Z1621,Z1621⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7774 u35 35) u40 40) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3828,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u85 Z1187 85),Z5305,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u34 Z2135 34),Z6906,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2943 121)⟩,⟨⟨Z560,Z4244,Z560,Z560⟩,⟨(R u27 Z1364 27),Z5582,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2378 u78 78),Z7190,(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3183⟩,⟨⟨Z765,Z4608,Z765,Z765⟩,⟨Z1509,Z5852,Z1509,Z1509⟩,⟨Z2582,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2582,Z2582⟩,Z3291⟩,⟨⟨(R u91 Z964 91),(R Z4840 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,(R (R Z6369 u40 40) u104 104),Z1646,Z1646⟩,⟨Z2790,(R (R (R Z7813 u40 40) u52 52) u104 104),Z2790,Z2790⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z4882 u8 8),Z1019,Z1019⟩,⟨(R Z1813 u100 100),(R (R Z6504 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2850⟩,⟨⟨(R u68 Z390 68),Z3880,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1225 u8 8),Z5415,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2226 44),(R (R Z6951 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4352 u86 86),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u27 Z1395 27),Z5699,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R Z7279 u52 52),Z2429,Z2429⟩,Z3207⟩,⟨⟨Z810,Z4696,Z810,Z810⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R Z6070 u40 40) u104 104),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2644,Z7554,Z2644,Z2644⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4955 u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1901 101),(R (R Z6611 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2889⟩,⟨⟨(R u14 Z478 14),(R Z4016 u8 8),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1253 u86 86),(R Z5462 u86 86),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u44 Z2242 44),(R (R Z7013 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u14 Z686 14),Z4428,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u91 Z1427 91),Z5749,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2454 44),Z7347,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3259⟩,⟨⟨(R u65 Z866 65),(R Z4776 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6237,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2698 u100 100),(R (R Z7706 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3380⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3792,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R Z1169 u21 21),Z5205,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2009 u104 104),(R Z6660 u52 52),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1345,(R Z5495 u86 86),Z1345,Z1345⟩,⟨Z2329,(R (R Z7147 u40 40) u104 104),Z2329,Z2329⟩,Z3155⟩,⟨⟨Z751,Z4524,Z751,Z751⟩,⟨Z1489,Z5813,Z1489,Z1489⟩,⟨Z2537,(R Z7425 u35 35),Z2537,Z2537⟩,Z3276⟩,⟨⟨Z925,(R (R Z4809 u8 8) u86 86),Z925,Z925⟩,⟨Z1627,Z6308,Z1627,Z1627⟩,⟨Z2758,(R (R Z7792 u35 35) u52 52),Z2758,Z2758⟩,Z3472⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3835,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,(R Z5318 u86 86),Z1193,Z1193⟩,⟨(R (R Z2165 u98 98) u108 108),Z6917,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z593 68),Z4260,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R Z7198 u52 52),Z2382,Z2382⟩,Z3188⟩,⟨⟨Z771,Z4624,Z771,Z771⟩,⟨Z1513,Z5869,Z1513,Z1513⟩,⟨(R Z2590 u98 98),(R Z7475 u52 52),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3295⟩,⟨⟨(R u91 Z973 91),(R Z4846 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z6380,Z1650,Z1650⟩,⟨(R Z2801 u86 86),(R (R Z7817 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z4856 u8 8),Z985,Z985⟩,⟨Z1655,(R (R Z6461 u40 40) u104 104),Z1655,Z1655⟩,Z2806⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1203,Z5354,Z1203,Z1203⟩,⟨Z2170,Z6927,Z2170,Z2170⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z608 68),Z4292,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1383 91),Z5624,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z7232,Z2401,Z2401⟩,Z3196⟩,⟨⟨Z776,Z4648,Z776,Z776⟩,⟨Z1518,Z5898,Z1518,Z1518⟩,⟨(R Z2616 u52 52),Z7509,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3300⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3620,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1028,(R Z4888 u8 8),Z1028,Z1028⟩,⟨(R u37 Z1885 37),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2857⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1235,(R Z5431 u86 86),Z1235,Z1235⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6976,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u14 Z675 14),Z4372,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u27 Z1400 27),Z5705,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,(R (R Z7299 u40 40) u104 104),Z2434,Z2434⟩,Z3219⟩,⟨⟨Z821,Z4716,Z821,Z821⟩,⟨(R u27 Z1558 27),(R (R Z6137 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2678,(R (R Z7661 u40 40) u104 104),Z2678,Z2678⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z5021,Z1107,Z1107⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z6616 u40 40) u52 52) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2898⟩,⟨⟨Z499,(R Z4036 u8 8),Z499,Z499⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5478 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z7024,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z691 14),Z4456,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7372 u40 40) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3265⟩,⟨⟨Z894,(R Z4782 u8 8),Z894,Z894⟩,⟨(R u91 Z1596 91),(R (R Z6261 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2729 101),(R (R Z7711 u40 40) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3388⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3816,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),(R Z5221 u86 86),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),(R Z6696 u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1353,(R Z5506 u86 86),Z1353,Z1353⟩,⟨(R u14 Z2348 14),Z7173,(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3173⟩,⟨⟨Z757,Z4544,Z757,Z757⟩,⟨Z1502,Z5837,Z1502,Z1502⟩,⟨(R u34 Z2560 34),(R Z7440 u52 52),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3281⟩,⟨⟨Z933,(R Z4817 u8 8),Z933,Z933⟩,⟨Z1635,(R (R Z6320 u40 40) u104 104),Z1635,Z1635⟩,⟨(R Z2774 u38 38),(R (R Z7806 u40 40) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),(R Z4870 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6472,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2824⟩,⟨⟨(R Z350 u69 69),Z3868,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1210,Z5386,Z1210,Z1210⟩,⟨(R Z2217 u108 108),Z6934,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u14 Z622 14),Z4312,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u91 Z1388 91),Z5659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,(R Z7259 u35 35),Z2407,Z2407⟩,Z3200⟩,⟨⟨Z787,Z4664,Z787,Z787⟩,⟨Z1527,Z5930,Z1527,Z1527⟩,⟨Z2626,(R Z7537 u35 35),Z2626,Z2626⟩,Z3304⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1032 68),(R Z4898 u8 8),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1891 101),(R Z6597 u35 35),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2863⟩,⟨⟨(R u65 Z443 65),(R Z3984 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1246,(R Z5441 u86 86),Z1246,Z1246⟩,⟨(R u44 Z2235 44),Z6986,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u14 Z679 14),Z4396,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1404 27),Z5734,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,(R (R Z7312 u40 40) u104 104),Z2439,Z2439⟩,Z3240⟩,⟨⟨(R Z825 u78 78),Z4732,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u27 Z1565 27),Z6188,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2686,(R (R Z7665 u40 40) u104 104),Z2686,Z2686⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5029,Z1111,Z1111⟩,⟨(R u37 Z1974 37),(R (R Z6622 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2907⟩,⟨⟨(R Z506 u78 78),Z4060,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5484 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z7060 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z726,Z4472,Z726,Z726⟩,⟨(R u85 Z1475 85),Z5799,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7376 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3269⟩,⟨⟨Z906,(R Z4797 u8 8),Z906,Z906⟩,⟨Z1614,Z6269,Z1614,Z1614⟩,⟨(R u101 Z2738 101),(R (R (R Z7771 u35 35) u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3823,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1183,Z5283,Z1183,Z1183⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6901,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z555 91),Z4224,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1357,Z5535,Z1357,Z1357⟩,⟨Z2372,(R (R Z7180 u40 40) u104 104),Z2372,Z2372⟩,Z3180⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨(R u14 Z1506 14),Z5849,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2574,(R (R Z7457 u35 35) u52 52),Z2574,Z2574⟩,Z3285⟩,⟨⟨(R u27 Z941 27),(R Z4827 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,(R Z6333 u52 52),Z1642,Z1642⟩,⟨(R Z2779 u38 38),(R (R Z7810 u40 40) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1015 u4 4) u52 52),(R Z4874 u8 8),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6501 u40 40) u104 104),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2837⟩,⟨⟨(R u68 Z384 68),Z3876,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1219,Z5399,Z1219,Z1219⟩,⟨Z2222,Z6940,Z2222,Z2222⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4336 u86 86),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1392 91),Z5677,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,(R (R Z7269 u40 40) u104 104),Z2421,Z2421⟩,Z3204⟩,⟨⟨(R Z802 u8 8),Z4684,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1547 u78 78) u86 86),Z6044,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2639,(R (R Z7543 u40 40) u104 104),Z2639,Z2639⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,(R Z4902 u8 8),Z1037,Z1037⟩,⟨(R u101 Z1896 101),(R (R Z6608 u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨Z459,(R Z4000 u8 8),Z459,Z459⟩,⟨(R Z1250 u86 86),(R Z5457 u86 86),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u44 Z2239 44),(R (R Z7010 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3096⟩,⟨⟨(R u14 Z683 14),Z4416,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u91 Z1424 91),Z5739,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2447 44),(R Z7339 u52 52),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3251⟩,⟨⟨(R Z829 u78 78),(R Z4770 u8 8),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u27 Z1572 27),(R (R Z6204 u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2695,Z7686,Z2695,Z2695⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3786,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1148,Z5053,Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R (R Z6627 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z510 u78 78),Z4080,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1330,(R Z5491 u86 86),Z1330,Z1330⟩,⟨(R u101 Z2317 101),(R (R Z7120 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z742,Z4508,Z742,Z742⟩,⟨(R u85 Z1482 85),Z5809,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2519 121),Z7400,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3273⟩,⟨⟨Z913,(R (R Z4805 u8 8) u86 86),Z913,Z913⟩,⟨Z1622,(R Z6280 u52 52),Z1622,Z1622⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7775 u35 35) u40 40) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3460⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z3829,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,⟨(R u85 Z1188 85),Z5307,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2150,(R (R Z6909 u40 40) u104 104),Z2150,Z2150⟩,(R u121 Z2944 121)⟩,⟨⟨Z565,Z4248,Z565,Z565⟩,⟨(R u27 Z1371 27),Z5584,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2379 u78 78),Z7191,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3184⟩,⟨⟨Z766,Z4612,Z766,Z766⟩,⟨(R u14 Z1510 14),Z5864,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2585,(R (R Z7465 u40 40) u104 104),Z2585,Z2585⟩,Z3292⟩,⟨⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R (R Z6370 u40 40) u104 104),Z1647,Z1647⟩,⟨Z2791,(R (R (R Z7814 u40 40) u52 52) u104 104),Z2791,Z2791⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1021 68),(R Z4883 u8 8),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1814 u100 100),Z6512,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2853⟩,⟨⟨(R u68 Z391 68),Z3881,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1227 u8 8),Z5416,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2227 44),Z6953,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z670 u69 69),(R Z4356 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1396 27),Z5700,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,Z7280,Z2430,Z2430⟩,Z3208⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6072 u40 40) u104 104),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2646,(R (R Z7635 u40 40) u104 104),Z2646,Z2646⟩,Z3312⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4957 u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6612 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2890⟩,⟨⟨Z483,(R Z4020 u8 8),Z483,Z483⟩,⟨Z1254,(R Z5463 u86 86),Z1254,Z1254⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7014 u40 40) u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u14 Z687 14),Z4436,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u91 Z1428 91),Z5750,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z7349 u52 52),Z2464,Z2464⟩,Z3260⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4777 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1586 91),Z6245,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2699 u100 100),(R (R Z7707 u40 40) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3382⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3810,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1170 u21 21),(R Z5214 u86 86),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2093 121),Z6664,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1347,(R Z5497 u86 86),Z1347,Z1347⟩,⟨(R u14 Z2339 14),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3158⟩,⟨⟨Z752,Z4528,Z752,Z752⟩,⟨(R u85 Z1493 85),Z5814,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,(R (R Z7426 u40 40) u104 104),Z2541,Z2541⟩,Z3277⟩,⟨⟨Z929,(R (R Z4810 u8 8) u86 86),Z929,Z929⟩,⟨Z1628,(R Z6313 u35 35),Z1628,Z1628⟩,⟨Z2764,(R Z7794 u35 35),Z2764,Z2764⟩,Z3491⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3854,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R Z5320 u86 86),Z1194,Z1194⟩,⟨(R Z2166 u108 108),Z6918,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z596 68),Z4264,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z7199,Z2388,Z2388⟩,Z3192⟩,⟨⟨Z772,Z4628,Z772,Z772⟩,⟨(R u14 Z1514 14),Z5870,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R Z2591 u98 98),Z7476,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3296⟩,⟨⟨(R u91 Z977 91),(R Z4847 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z6381,Z1651,Z1651⟩,⟨(R Z2802 u86 86),Z7841,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R Z4857 u8 8),Z989,Z989⟩,⟨Z1656,(R (R Z6462 u40 40) u104 104),Z1656,Z1656⟩,Z2811⟩,⟨⟨(R Z347 u69 69),Z3862,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1205,Z5360,Z1205,Z1205⟩,⟨Z2207,(R Z6928 u52 52),Z2207,Z2207⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z614 u108 108),Z4300,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1384 91),Z5636,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,(R (R Z7240 u40 40) u104 104),Z2403,Z2403⟩,Z3197⟩,⟨⟨Z777,Z4652,Z777,Z777⟩,⟨(R u14 Z1519 14),Z5906,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7514 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3301⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3632,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u68 Z1029 68),(R Z4891 u8 8),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6577 u35 35),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2858⟩,⟨⟨(R u65 Z434 65),Z3888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,(R Z5432 u86 86),Z1236,Z1236⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6978 u52 52),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u14 Z676 14),Z4376,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u27 Z1401 27),Z5706,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z7301,Z2435,Z2435⟩,Z3233⟩,⟨⟨Z822,Z4720,Z822,Z822⟩,⟨(R u27 Z1559 27),(R (R Z6138 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2680,(R (R Z7662 u40 40) u104 104),Z2680,Z2680⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨Z1958,(R (R Z6618 u40 40) u104 104),Z1958,Z1958⟩,Z2900⟩,⟨⟨Z500,(R Z4040 u8 8),Z500,Z500⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5479 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z7026,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z694 14),Z4460,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R Z1468 u21 21),Z5793,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7373 u40 40) u52 52) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3266⟩,⟨⟨Z898,(R Z4783 u8 8),Z898,Z898⟩,⟨(R u91 Z1597 91),(R (R Z6262 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2732 101),(R Z7719 u52 52),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3390⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3817,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1178 85),Z5233,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2109 121),(R Z6697 u52 52),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z548 91),Z4204,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1354,(R Z5507 u86 86),Z1354,Z1354⟩,⟨(R Z2350 u38 38),Z7174,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3174⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨(R u14 Z1503 14),Z5841,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2563 u52 52),Z7441,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3282⟩,⟨⟨(R Z934 u86 86),(R Z4819 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1636,Z6325,Z1636,Z1636⟩,⟨(R Z2776 u38 38),(R (R Z7807 u40 40) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1012 u4 4) u52 52),(R Z4871 u8 8),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6477 u52 52),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2829⟩,⟨⟨(R Z352 u69 69),Z3873,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1212,Z5387,Z1212,Z1212⟩,⟨(R Z2219 u108 108),Z6935,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z644,(R Z4320 u86 86),Z644,Z644⟩,⟨(R u91 Z1389 91),Z5661,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R (R Z7266 u40 40) u104 104),Z2414,Z2414⟩,Z3201⟩,⟨⟨(R u14 Z789 14),Z4668,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1530,(R Z5938 u52 52),Z1530,Z1530⟩,⟨Z2627,(R (R Z7540 u40 40) u104 104),Z2627,Z2627⟩,Z3305⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1033,(R Z4899 u8 8),Z1033,Z1033⟩,⟨(R u101 Z1892 101),(R (R Z6605 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2868⟩,⟨⟨(R u65 Z447 65),(R Z3988 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1247,(R Z5443 u86 86),Z1247,Z1247⟩,⟨(R u44 Z2236 44),(R Z6988 u52 52),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u14 Z680 14),Z4400,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u91 Z1421 91),Z5735,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),Z7317,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3245⟩,⟨⟨(R Z826 u78 78),(R Z4742 u8 8),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1566 27),(R (R Z6201 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,(R (R Z7666 u40 40) u104 104),Z2688,Z2688⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1112,Z5032,Z1112,Z1112⟩,⟨(R u101 Z1995 101),(R (R Z6624 u40 40) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2908 u104 104)⟩,⟨⟨(R Z507 u78 78),(R Z4064 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R Z5487 u86 86),Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z7074 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z728,Z4480,Z728,Z728⟩,⟨Z1476,Z5805,Z1476,Z1476⟩,⟨(R u57 Z2490 57),Z7383,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩,⟨⟨Z908,(R (R Z4799 u8 8) u86 86),Z908,Z908⟩,⟨Z1615,Z6272,Z1615,Z1615⟩,⟨(R u101 Z2740 101),(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3443⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z3824,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨Z1184,Z5292,Z1184,Z1184⟩,⟨(R u44 Z2130 44),Z6902,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z557 91),Z4228,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨Z2376,Z7182,Z2376,Z2376⟩,Z3181⟩,⟨⟨Z763,Z4600,Z763,Z763⟩,⟨Z1507,Z5850,Z1507,Z1507⟩,⟨Z2578,(R (R Z7462 u40 40) u104 104),Z2578,Z2578⟩,Z3288⟩,⟨⟨(R u27 Z945 27),(R Z4836 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,Z6353,Z1644,Z1644⟩,⟨Z2781,(R (R Z7811 u40 40) u104 104),Z2781,Z2781⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R Z4875 u8 8),Z1016,Z1016⟩,⟨Z1811,(R (R Z6502 u40 40) u104 104),Z1811,Z1811⟩,Z2839⟩,⟨⟨(R u68 Z385 68),Z3877,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1222 u8 8),Z5410,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2224 44),(R Z6942 u52 52),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4344 u86 86),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1393 91),Z5678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,(R (R Z7270 u40 40) u104 104),Z2424,Z2424⟩,Z3205⟩,⟨⟨Z808,Z4688,Z808,Z808⟩,⟨(R Z1548 u86 86),Z6048,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2641,(R (R Z7544 u40 40) u104 104),Z2641,Z2641⟩,Z3309⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R u85 Z1079 85),(R Z4903 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1898 101),(R (R Z6609 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2886⟩,⟨⟨(R u14 Z471 14),(R Z4004 u8 8),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1251 u86 86),(R Z5460 u86 86),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z7011 u40 40) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u14 Z684 14),Z4420,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u91 Z1425 91),Z5747,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2448 44),(R Z7344 u35 35),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3257⟩,⟨⟨(R u65 Z859 65),(R Z4773 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z6210,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2696 u100 100),(R (R (R Z7697 u35 35) u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3787,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1154,Z5199,Z1154,Z1154⟩,⟨(R u101 Z1999 101),(R (R Z6628 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z511 u78 78),Z4088,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1331,(R Z5492 u86 86),Z1331,Z1331⟩,⟨(R u101 Z2320 101),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨Z1483,Z5811,Z1483,Z1483⟩,⟨(R u121 Z2523 121),(R (R Z7403 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3274⟩,⟨⟨Z918,(R (R Z4806 u8 8) u86 86),Z918,Z918⟩,⟨Z1624,Z6289,Z1624,Z1624⟩,⟨Z2753,(R Z7782 u35 35),Z2753,Z2753⟩,Z3465⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3830,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨(R u85 Z1189 85),Z5308,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2162,Z6911,Z2162,Z2162⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z578 44),Z4252,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1374 27),Z5586,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2380 u78 78),(R (R Z7194 u40 40) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3186⟩,⟨⟨Z768,Z4616,Z768,Z768⟩,⟨Z1511,Z5866,Z1511,Z1511⟩,⟨(R Z2588 u98 98),(R (R Z7466 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3293⟩,⟨⟨(R u91 Z970 91),(R Z4843 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,(R (R Z6371 u40 40) u104 104),Z1648,Z1648⟩,⟨Z2796,(R (R Z7815 u40 40) u104 104),Z2796,Z2796⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u68 Z1025 68),(R Z4885 u8 8),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1815 u100 100),(R (R (R Z6569 u35 35) u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2854⟩,⟨⟨Z393,Z3882,Z393,Z393⟩,⟨Z1232,(R Z5422 u86 86),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6955 u52 52),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u14 Z672 14),(R Z4360 u86 86),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u27 Z1397 27),Z5702,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,Z7282,Z2431,Z2431⟩,Z3209⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨(R (R Z1552 u78 78) u86 86),Z6080,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2674,Z7640,Z2674,Z2674⟩,Z3313⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3745,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4959 u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1939 101),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2892⟩,⟨⟨Z488,(R Z4024 u8 8),Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5475 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R (R Z7015 u40 40) u104 104),Z2276,Z2276⟩,(R Z3103 u108 108)⟩,⟨⟨(R u14 Z688 14),Z4444,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1429 91),Z5751,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2465,Z2465⟩,Z3262⟩,⟨⟨(R u65 Z872 65),(R Z4778 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),Z6248,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2700,Z2700⟩,Z3384⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3811,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1173,(R Z5215 u86 86),Z1173,Z1173⟩,⟨(R u121 Z2096 121),(R Z6673 u52 52),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z531 27),Z4108,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1350,(R Z5503 u86 86),Z1350,Z1350⟩,⟨Z2341,(R (R Z7149 u40 40) u104 104),Z2341,Z2341⟩,Z3166⟩,⟨⟨Z753,Z4532,Z753,Z753⟩,⟨Z1496,Z5815,Z1496,Z1496⟩,⟨(R u34 Z2547 34),Z7431,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3278⟩,⟨⟨(R Z930 u86 86),(R (R Z4811 u8 8) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1629,(R (R Z6317 u40 40) u104 104),Z1629,Z1629⟩,⟨Z2766,(R (R Z7803 u40 40) u104 104),Z2766,Z2766⟩,Z3495⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3858,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1199,Z5331,Z1199,Z1199⟩,⟨(R (R Z2167 u98 98) u108 108),Z6921,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z602 68),Z4268,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1380 91),Z5604,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z7203,Z2389,Z2389⟩,Z3193⟩,⟨⟨Z773,Z4636,Z773,Z773⟩,⟨Z1515,Z5871,Z1515,Z1515⟩,⟨(R Z2592 u98 98),Z7501,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3297⟩,⟨⟨(R u91 Z979 91),(R Z4848 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R Z6385 u52 52),Z1652,Z1652⟩,(R Z2803 u86 86),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3577,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z990,(R Z4858 u8 8),Z990,Z990⟩,⟨Z1657,(R (R Z6464 u40 40) u104 104),Z1657,Z1657⟩,Z2813⟩,⟨⟨(R Z348 u69 69),Z3864,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨Z2211,Z6929,Z2211,Z2211⟩,(R u57 Z2955 57)⟩,⟨⟨Z618,Z4304,Z618,Z618⟩,⟨(R u91 Z1385 91),Z5637,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z7242,Z2404,Z2404⟩,Z3198⟩,⟨⟨(R u14 Z778 14),Z4656,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u14 Z1520 14),(R Z5918 u35 35),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2621,Z7519,Z2621,Z2621⟩,Z3302⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3633,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1030,(R Z4892 u8 8),Z1030,Z1030⟩,⟨(R u101 Z1889 101),(R (R Z6585 u35 35) u52 52),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2859⟩,⟨⟨(R u65 Z437 65),Z3890,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1244,(R Z5434 u86 86),Z1244,Z1244⟩,⟨(R u44 Z2233 44),Z6979,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u14 Z677 14),Z4380,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u27 Z1402 27),Z5707,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2436 44),(R Z7303 u52 52),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3234⟩,⟨⟨Z823,Z4724,Z823,Z823⟩,⟨(R u27 Z1560 27),(R (R Z6140 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2682,(R (R (R Z7663 u40 40) u52 52) u104 104),Z2682,Z2682⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1109,Z5025,Z1109,Z1109⟩,⟨(R u37 Z1972 37),(R (R Z6620 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2903⟩,⟨⟨Z501,(R Z4044 u8 8),Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5480 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z7031 u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u14 Z695 14),Z4464,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R Z1469 u21 21),Z5796,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2485 u104 104),(R (R Z7374 u40 40) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3267⟩,⟨⟨Z901,(R Z4787 u8 8),Z901,Z901⟩,⟨(R u91 Z1598 91),(R (R Z6263 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2734 101),Z7720,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3415⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3818,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,Z5281,Z1180,Z1180⟩,⟨Z2112,Z6704,Z2112,Z2112⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z550 91),Z4212,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,(R Z5508 u86 86),Z1355,Z1355⟩,⟨Z2361,Z7177,Z2361,Z2361⟩,Z3175⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨Z1504,Z5847,Z1504,Z1504⟩,⟨Z2568,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2568,Z2568⟩,Z3283⟩,⟨⟨(R Z935 u86 86),(R Z4824 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1640,Z6328,Z1640,Z1640⟩,⟨(R Z2777 u38 38),(R (R (R Z7808 u40 40) u52 52) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z4872 u8 8),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6484,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2830⟩,⟨⟨(R u68 Z380 68),Z3874,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1214,Z5388,Z1214,Z1214⟩,⟨(R Z2220 u108 108),(R Z6937 u35 35),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z656,(R Z4324 u86 86),Z656,Z656⟩,⟨(R u91 Z1390 91),Z5672,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z7267 u40 40) u104 104),Z2415,Z2415⟩,Z3202⟩,⟨⟨(R u14 Z793 14),Z4672,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1533,Z6038,Z1533,Z1533⟩,⟨Z2630,(R (R Z7541 u40 40) u104 104),Z2630,Z2630⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u68 Z1034 68),(R Z4900 u8 8),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1894 101),(R (R Z6606 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2874⟩,⟨⟨(R u65 Z450 65),(R (R Z3992 u8 8) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1248 u86 86),(R Z5445 u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u14 Z681 14),Z4408,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u91 Z1422 91),Z5736,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),(R (R Z7335 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3246⟩,⟨⟨(R Z827 u78 78),(R Z4768 u8 8),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u27 Z1570 27),(R (R Z6202 u40 40) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2691,(R Z7674 u52 52),Z2691,Z2691⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3783,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R u101 Z1996 101),(R (R Z6625 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z508 u78 78),Z4068,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1324,(R Z5488 u86 86),Z1324,Z1324⟩,⟨(R u101 Z2313 101),(R (R Z7087 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z733,Z4488,Z733,Z733⟩,⟨Z1477,Z5807,Z1477,Z1477⟩,⟨(R u57 Z2499 57),(R Z7384 u52 52),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3271⟩,⟨⟨Z909,(R (R Z4801 u8 8) u86 86),Z909,Z909⟩,⟨Z1620,Z6276,Z1620,Z1620⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7773 u35 35) u40 40) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3825,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u85 Z1186 85),Z5297,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6903,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z558 91),Z4232,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),Z5556,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2377 u78 78),Z7188,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3182⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R u14 Z1508 14),Z5851,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2580,(R (R Z7463 u40 40) u104 104),Z2580,Z2580⟩,Z3290⟩,⟨⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1645,(R Z6365 u35 35),Z1645,Z1645⟩,⟨Z2784,(R (R (R Z7812 u40 40) u52 52) u104 104),Z2784,Z2784⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1018 68),(R Z4876 u8 8),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1812 u100 100),(R (R Z6503 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2841⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,⟨(R Z1224 u8 8),Z5413,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6943,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4348 u86 86),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨Z2427,(R (R Z7271 u40 40) u104 104),Z2427,Z2427⟩,Z3206⟩,⟨⟨Z809,Z4692,Z809,Z809⟩,⟨(R Z1549 u78 78),Z6060,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2642,(R (R Z7545 u40 40) u104 104),Z2642,Z2642⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4953 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1899 101),(R (R Z6610 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2887⟩,⟨⟨(R u14 Z472 14),(R Z4008 u8 8),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1252,(R Z5461 u86 86),Z1252,Z1252⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3100⟩,⟨⟨(R u14 Z685 14),Z4424,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u91 Z1426 91),Z5748,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,(R (R Z7345 u40 40) u104 104),Z2451,Z2451⟩,Z3258⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4775 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1584 91),Z6233,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2697 u100 100),(R Z7699 u35 35),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3789,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1158,Z5201,Z1158,Z1158⟩,⟨(R u101 Z2000 101),(R Z6657 u52 52),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨Z1344,(R Z5493 u86 86),Z1344,Z1344⟩,⟨(R u101 Z2322 101),(R (R Z7146 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨(R u85 Z1487 85),Z5812,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2529 121),Z7405,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3275⟩,⟨⟨Z924,(R (R Z4807 u8 8) u86 86),Z924,Z924⟩,⟨Z1626,Z6304,Z1626,Z1626⟩,⟨Z2755,(R (R Z7791 u35 35) u52 52),Z2755,Z2755⟩,Z3470⟩⟩,⟨⟨⟨Z300,Z3832,Z300,Z300⟩,⟨(R u85 Z1190 85),Z5312,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6913 u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2946⟩,⟨⟨(R Z586 u4 4),(R Z4256 u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1377 27),Z5587,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2381 u78 78),Z7196,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3187⟩,⟨⟨Z770,Z4620,Z770,Z770⟩,⟨(R u14 Z1512 14),Z5868,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2589,(R (R Z7467 u40 40) u104 104),Z2589,Z2589⟩,Z3294⟩,⟨⟨(R u91 Z971 91),(R Z4845 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,(R (R Z6372 u40 40) u104 104),Z1649,Z1649⟩,⟨Z2800,(R (R Z7816 u40 40) u104 104),Z2800,Z2800⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,(R Z4886 u8 8),Z1026,Z1026⟩,⟨Z1817,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1817,Z1817⟩,Z2855⟩,⟨⟨(R u68 Z396 68),Z3883,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1233,(R Z5424 u86 86),Z1233,Z1233⟩,⟨(R u44 Z2229 44),Z6956,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u14 Z673 14),(R Z4364 u86 86),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u27 Z1398 27),Z5703,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,Z7293,Z2432,Z2432⟩,Z3210⟩,⟨⟨Z813,Z4708,Z813,Z813⟩,⟨Z1553,(R Z6088 u52 52),Z1553,Z1553⟩,⟨Z2675,(R (R (R Z7652 u35 35) u40 40) u104 104),Z2675,Z2675⟩,Z3314⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3746,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4962 u86 86),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1940 101),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2894⟩,⟨⟨Z489,(R Z4028 u8 8),Z489,Z489⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5476 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z7022,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨(R u14 Z689 14),Z4448,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1430 91),Z5752,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R Z7364 u35 35),Z2471,Z2471⟩,Z3263⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4780 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),Z6252,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R (R Z7709 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3385⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3813,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u85 Z1175 85),(R Z5216 u86 86),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),Z6684,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,(R Z5504 u86 86),Z1351,Z1351⟩,⟨(R u14 Z2342 14),(R (R Z7150 u40 40) u104 104),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3170⟩,⟨⟨Z754,Z4536,Z754,Z754⟩,⟨Z1500,Z5816,Z1500,Z1500⟩,⟨(R u34 Z2551 34),(R (R Z7436 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3279⟩,⟨⟨(R Z931 u86 86),(R (R Z4812 u8 8) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1631,(R (R Z6318 u40 40) u104 104),Z1631,Z1631⟩,⟨Z2768,(R (R (R Z7804 u40 40) u52 52) u104 104),Z2768,Z2768⟩,Z3496⟩⟩,⟨⟨⟨Z331,Z3859,Z331,Z331⟩,⟨Z1201,Z5333,Z1201,Z1201⟩,⟨(R Z2168 u98 98),(R (R Z6924 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2950 57)⟩,⟨⟨Z603,Z4272,Z603,Z603⟩,⟨(R u91 Z1381 91),Z5606,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R (R Z7207 u40 40) u104 104),Z2392,Z2392⟩,Z3194⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨(R u14 Z1516 14),Z5872,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R Z2593 u98 98),(R (R Z7504 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3298⟩,⟨⟨(R u91 Z980 91),(R Z4852 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6449,Z1653,Z1653⟩,(R Z2804 u86 86),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32163 ok32163)
