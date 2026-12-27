import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s33825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 8707755000186771390490) (lf 57349)) (node (lf 8191075032088930599054) (lf 1135014319756378152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 8265006119719660945432) (lf 17114325167) (lf 17114325167)) (node (lf 55531981545509) (lf 7896044232040197341236) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9740205152082650513412) (lf 3342661) (lf 129757271130206) (lf 9740205152082650513412)) (node (lf 125906229436549) (lf 1026919680415924276) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646789) (lf 7895990175650529263644) (lf 1646789) (lf 1646789)) (node (lf 893035) (lf 9150593976835685220424) (lf 893035) (lf 893035))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 9150359766565317345310) (lf 15101206729) (lf 15101206729)) (node (lf 16175177937) (lf 103363220307976) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008792731) (lf 1035935127148740636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 1135039056821846128) (lf 1548349) (lf 1548349)) (node (lf 1117010369560772760) (lf 9298167911833444024360) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139104664527037) (lf 1163278) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335435) (lf 3195163) (lf 107762877497376) (lf 1335435)) (node (lf 10625756950164884652056) (lf 1008900883859898412) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 811075) (lf 9150611964845915668504) (lf 811075) (lf 811075)) (node (lf 15906676901) (lf 9298239976024551850036) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206988891270258692) (lf 3490133) (lf 130855037943876) (lf 1206988891270258692)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 8264979100320919928860) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 9150621006130030886998) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 837753102903230488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1117009268907638868) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 8486340030305348829214) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 130851011411976) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477261) (lf 878300893987373086) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 7084252369413516525592) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701915) (lf 9371783753541599313964) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204511576254) (lf 8191048004439824875540) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 7305757420083579682852) (lf 9463472261)) (node (lf 12953329821) (lf 864786795295408174) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 8264852999531353325596) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9150593969139103825978) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722761) (lf 3506533) (lf 9597722761) (lf 9597722761)) (node (lf 101716168319113) (lf 900825487919087680) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 9371846795140289593372) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 9372081028500401651824) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619768329) (lf 1080971123154092056) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954029718) (lf 1144031966183538774) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540282755446358086) (lf 9298194927933650157598) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 16980549813) (lf 90169349013516) (lf 16980549813) (lf 16980549813))) (node (node (lf 6936696433977169445004) (lf 1080971123556745246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557138605) (lf 8486213926217247342616) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 8412724198492798189612) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389533793) (lf 103364025614356) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 108864805060676) (lf 4764852231)) (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 6420241642551826022428) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175112361) (lf 8855446067257749012544) (lf 16175112361) (lf 16175112361))) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (node (lf 33538124849165) (lf 1135012668542779456) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165199) (lf 9150620974244193681436) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485287) (lf 7231817306008113594376) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805780629) (lf 878300893853155356) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 1080989267981631588) (lf 12953526441) (lf 12953526441)) (node (lf 16711868617) (lf 8412553059507934543912) (lf 16711868617) (lf 16711868617)) (node (lf 17114833147) (lf 122055186694156) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 900827139132686376) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 6862999526919656341528) (lf 4362592315) (lf 4362592315)) (node (lf 15101321425) (lf 9298059828740921819182) (lf 15101321425) (lf 15101321425)) (node (lf 3449251) (lf 6936714446720102334490) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 129752707727386) (lf 286739)) (node (lf 8191210140077751713934) (lf 878297596391964716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568160) (lf 9371810764144247308312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 64328208785445) (lf 9150422829054728552500) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10268778629) (lf 3457353) (lf 107764756545596) (lf 10268778629)) (node (lf 8412526037914533249156) (lf 1080962875944468532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399305) (lf 9297942725255005323292) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 9371981927318366765128) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 702645109250031640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130853629116558) (lf 1144024269602144328) (lf 130853629116558) (lf 130853629116558)) (node (lf 1728595) (lf 6862999530218191224862) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 8707745983091911983112) (lf 958547) (lf 958547))) (node (node (lf 8043618172539944263818) (lf 1116999920441557020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 1135043454868357240) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 9298239969427482083368) (lf 8255168603) (lf 8255168603)) (node (lf 139105000063164) (lf 7305793436785970806798) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1597603) (lf 3359007) (lf 114359947362336) (lf 1597603)) (node (lf 10805829789) (lf 1035935128222482476) (lf 10805829789) (lf 10805829789)) (node (lf 1859779) (lf 9150666008041444212760) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 8855301948771138011194) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 8707800060372300988486) (lf 7527046286980775231620)) (node (lf 8486285992611741450374) (lf 1026922978950807610) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 9150422815860589019164) (lf 1794243) (lf 1794243)) (node (lf 139104396091621) (lf 9298240000213807661152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838675991) (lf 900803497686532120) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925844) (lf 1144030866671910996) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1531270608053633044) (lf 9298023791147809767454) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389566565) (lf 78074720927756) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020867438799962124) (lf 878307491057238046) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 8486204919017992585240) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 9371810775139363586092) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849841) (lf 7231844334202947633172) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 8781496945983028166692) (lf 10000375941)) (node (lf 15100813465) (lf 954858787842981934) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 9150296715071022415900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 9150620990736868098106) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026924169) (lf 3457383) (lf 14026924169) (lf 14026924169)) (node (lf 828755251310133384) (lf 963875882702389312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989319) (lf 8855401011470265925660) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 7231754255613330292744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84626873552489231146975240) (lf 1135014318682636312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825639449) (lf 1035951072684589152) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 7822194198753371848744) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 108861046964236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 846763051944411276) (lf 1135014319085289502) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472877) (lf 6862945483724127797272) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699514015) (lf 9150611975841031946284) (lf 140202699514015) (lf 140202699514015)) (node (lf 8121098305) (lf 8781532965983954173972) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 130855037943876) (lf 11208302727)) (node (lf 55528357437477) (lf 1144021519413788718) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 7379472334386467536924) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 8855464081656258527296) (lf 16712081609) (lf 16712081609))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884133) (lf 954873081494143048) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 9372026939125384740892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 87970057289736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805780617) (lf 878307490923020316) (lf 10805780617) (lf 10805780617)) (node (lf 16711622825) (lf 1135032463510175844) (lf 16711622825) (lf 16711622825)) (node (lf 16711950549) (lf 8265006128515753967656) (lf 16711950549) (lf 16711950549)) (node (lf 17114816747) (lf 7231790287708884205582) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 963877533915988008) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 8486313005409049673752) (lf 4228341807) (lf 4228341807)) (node (lf 123709957996704) (lf 8486511175887282241582) (lf 123709957996704) (lf 123709957996704)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8707601881097975398432) (lf 1204357)) (node (lf 53328528793629) (lf 878304193461829676) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624304824) (lf 9298122867041077215256) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382180388) (lf 9298023803242437673012) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7379454317793297612932) (lf 3342667) (lf 122058407919676) (lf 7379454317793297612932)) (node (lf 3154452519) (lf 1135006071473012788) (lf 3154452519) (lf 3154452519)) (node (lf 745539) (lf 7896017197248293535772) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 9298276015816687157320) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 756688309610414104) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 8264952079822667284510) (lf 6107619411) (lf 6107619411)) (node (lf 1666398940121808978) (lf 8707754990291166740488) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 18143888236565) (lf 1144021518205829148) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 1144052853146370172) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696389844703002650) (lf 9372080988917983051816) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523735103) (lf 122055320911886) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483101701) (lf 3178785) (lf 107763145932836) (lf 2483101701)) (node (lf 106113677910169) (lf 1116999921515298860) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940559313576148996) (lf 9372062965723380514840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8412616119798322495546) (lf 1892455) (lf 1892455))) (node (node (lf 1216014782356905990) (lf 3490139) (lf 8707863110767084290118) (lf 1216014782356905990)) (node (lf 1333096278779019300) (lf 1080966174479351866) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925259) (lf 7896071240443822080028) (lf 1925259) (lf 1925259)) (node (lf 139104127590605) (lf 9372081019704308629600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 963853892469833752) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 1026938375871692886) (lf 319511) (lf 319511)) (node (lf 14295916741) (lf 9150548917749667250206) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 81373255860236) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914654638235) (lf 963857191004717086) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187741) (lf 6420178589958019465240) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 9371846803936382615596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523817057) (lf 6936714443421567451156) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 8707800041680603316260) (lf 13221666949)) (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 6420223628153316507676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023721) (lf 9372026955618059157562) (lf 15504023721) (lf 15504023721))) (node (node (lf 14027071629) (lf 3244397) (lf 14027071629) (lf 14027071629)) (node (lf 1342130966965354530) (lf 1026926277485690944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6375989263) (lf 8855446047466539712540) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 78074452492296) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428900450345598984) (lf 878288799225069596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 1117015865977405536) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 9371720700947792756776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114361) (lf 129751768203276) (lf 16712114361) (lf 16712114361))) (node (node (lf 52229017165851) (lf 878296496611885096) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 9371702677753190219800) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 9298239971626505338924) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162371) (lf 8191291198819703324692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 129755660517446) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 878307492533633076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 8855211860285916020764) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664420122824) (lf 9298239982621621616704) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 945840594210685075) (lf 3473785) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 129754989961380) (lf 1008916280780783688) (lf 129754989961380) (lf 129754989961380)) (node (lf 1513262256791076936) (lf 6862945487022662680606) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1974385) (lf 90169080578056) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1117019160754192486) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711852185) (lf 8265042157312772997160) (lf 16711852185) (lf 16711852185)) (node (lf 16846119099) (lf 7231817309306648477710) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 7822257240352062128152) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 9298185929530488422446) (lf 15772459235) (lf 15772459235)) (node (lf 3326217) (lf 130852219371546) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 122056528871456) (lf 1204359)) (node (lf 35736342732825) (lf 900827139401121836) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115490054304) (lf 9150593950447406153752) (lf 106115490054304) (lf 106115490054304)) (node (lf 130307497681061) (lf 8855446060660679245876) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3293521) (lf 8781541999571487998020) (lf 1155085)) (node (lf 6912532487) (lf 864793392365174842) (lf 6912532487) (lf 6912532487)) (node (lf 1679555) (lf 9150395794262824747036) (lf 1679555) (lf 1679555)) (node (lf 68727060930605) (lf 9298167936022699835476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 783709907374686232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716797751741415444) (lf 1035944475614822484) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14295916691) (lf 9297969747952281223198) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 8707800026287440527368) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025429) (lf 878296495940796446) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 6346382606463792283672) (lf 35738221977629) (lf 35738221977629)) (node (lf 14698569883) (lf 7084387488397454164012) (lf 14698569883) (lf 14698569883)) (node (lf 140204578824415) (lf 6936669407425293664276) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 122056797306916) (lf 4630618117)) (node (lf 123708011454623) (lf 1144021519279570988) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 6641539521041959993372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1612349146650951718) (lf 9150548933142830039098) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 10671480967) (lf 3514795) (lf 129757271130206) (lf 10671480967)) (node (lf 1333096278779002888) (lf 1135009370007896122) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 14027432077) (lf 9150449837458353291292) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368016167084) (lf 9372081021903331885156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 1026927927625547800) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1117010368419266646) (lf 1515671) (lf 1515671)) (node (lf 14295802005) (lf 8855446048566051340318) (lf 14295802005) (lf 14295802005)) (node (lf 16712114389) (lf 84671790792716) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223348365) (lf 1026907585788018718) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021045) (lf 7822131139562495524888) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 9371900847131911159852) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523620417) (lf 1212436) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 130852890460196) (lf 1543577607)) (node (lf 11208532131) (lf 1035935128356700206) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8412471988117571960860) (lf 1646665) (lf 1646665)) (node (lf 16711999657) (lf 9150485886046581620800) (lf 16711999657) (lf 16711999657))) (node (node (lf 114358739894408) (lf 3309935) (lf 114358739894408) (lf 114358739894408)) (node (lf 7315234853) (lf 1080969473014235200) (lf 7315234853) (lf 7315234853)) (node (lf 16040730831) (lf 8486529180390187106332) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058063) (lf 7305577260705321746440) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893333) (lf 783712106397941788) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 1144037463741677664) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 9297942731852075089960) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 8191237151226128269324) (lf 8389615707) (lf 8389615707))) (node (node (lf 52231030431759) (lf 878300894658461736) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401632412) (lf 9371720692151699734552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338129) (lf 9372080991117006307372) (lf 6510338129) (lf 6510338129)) (node (lf 3260675) (lf 8781650059574266019860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3178821) (lf 130855843250256) (lf 1122313)) (node (lf 125906229436579) (lf 954870335466537012) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 6641611578635998052380) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664419893416) (lf 9372081002112122585152) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 1035937878545055816) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 7822194193255813709854) (lf 14027432137) (lf 14027432137)) (node (lf 7584194641) (lf 1114120) (lf 7584194641) (lf 7584194641))) (node (node (lf 32437673615379) (lf 1008913529384468508) (lf 32437673615379) (lf 32437673615379)) (node (lf 137451705696443) (lf 1144040758518464614) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711753881) (lf 8412724196293774934056) (lf 16711753881) (lf 16711753881)) (node (lf 68727732019261) (lf 90169483231246) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592731) (lf 1080971124227833896) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 8486340027006813945880) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 9298239972726016966702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260685) (lf 107762474844186) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 8781541976481743814682) (lf 286725)) (node (lf 8191210140627843104918) (lf 1144006673658003496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 8855301930079440338968) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918533) (lf 8264979113515059462196) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152083657170950) (lf 3162439) (lf 130856782774366) (lf 9740205152083657170950)) (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 8264925057125391384604) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 9298167929425630068808) (lf 7449960547) (lf 7449960547))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458745999) (lf 1135017066589290568) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 9297933719155262193694) (lf 16174948553) (lf 16174948553)) (node (lf 132507124990160) (lf 7305793433487435923464) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120409073901723) (lf 1080949681804935196) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026805) (lf 1135039060579942512) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253129368) (lf 9371954888128416448552) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105000128748) (lf 122055320911886) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597579) (lf 3375389) (lf 8191237162221244547104) (lf 1597579)) (node (lf 10625756967207516225564) (lf 1008913530458210348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1614019) (lf 9298185917435860516888) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9372026952319524274228) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 3539285) (lf 8781650085962545086532) (lf 11610988677)) (node (lf 11745419399) (lf 963872584167505978) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 8412553052910864777244) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314358828) (lf 9372026971011221946454) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309060) (lf 878304192119652376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 1135023663659057236) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 9150422816960100646942) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 8707863076682223829000) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537050976269) (lf 837756401438113822) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 7895909108658213191704) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 8855301941074556616748) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203706269886) (lf 8781343814799604269076) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 103365099356196) (lf 10000343173)) (node (lf 15100813469) (lf 878307492130979886) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 8412426952121298173980) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 8486529196882861523002) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805698701) (lf 3539301) (lf 10805698701) (lf 10805698701)) (node (lf 12416524453) (lf 900827140743299136) (lf 12416524453) (lf 12416524453)) (node (lf 6376005711) (lf 8855392004271011168284) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 9372081032898448162936) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 1116976279800709144) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1026943869671735392) (lf 1515577) (lf 1515577)) (node (lf 1540282755446358038) (lf 9298239963929923944478) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16443547861) (lf 6936714439023520940044) (lf 16443547861) (lf 16443547861))) (node (node (lf 720662262378037388) (lf 1116979578335592478) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557138589) (lf 9150296712871999160344) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612319) (lf 8855446056262632734764) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389533761) (lf 8191201126827155750932) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 1605700) (lf 4764917767)) (node (lf 55528088969251) (lf 1135002772938129454) (lf 55528088969251) (lf 55528088969251)) (node (lf 1477224663142154308) (lf 6641602571436743295004) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16711983305) (lf 9150593972437638709312) (lf 16711983305) (lf 16711983305))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 9298194926834138529820) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 84671522357256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 837755301926486044) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 1117018061242564708) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 8486340035802906968104) (lf 14430052505) (lf 14430052505)) (node (lf 16980599019) (lf 129751768203276) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 954855489308098600) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 7896017195049270280216) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 9371846805035894243374) (lf 15101321377) (lf 15101321377)) (node (lf 3482023) (lf 90170288537626) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 130852219371546) (lf 9518817198302440767492)) (node (lf 1318945) (lf 810742500255236140) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 8265042148516679974936) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382426180) (lf 9297996781644673400884) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11342651529) (lf 3490121) (lf 8707746011679214305340) (lf 11342651529)) (node (lf 8412526040113556504708) (lf 1080971125033140276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399305) (lf 9371729701549977747484) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 9150666034429723279432) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 878287699444989976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130854635823246) (lf 963886877818667092) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 7379508364282998194206) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 7674737322161552801800) (lf 1007715) (lf 1007715))) (node (node (lf 8043618171440365453450) (lf 1134992877333479452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 1135043458626453624) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 9372026945722454507560) (lf 6376087579) (lf 6376087579)) (node (lf 139104597409980) (lf 107761669537806) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 122056528871456) (lf 7158066364012550996100)) (node (lf 106113677910173) (lf 1080958477897957420) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 9298239960631389061144) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 9150449853951027707962) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3473751) (lf 122059079008326) (lf 1171471)) (node (lf 1384489) (lf 1026927929907249210) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 9297996768450533867548) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 9372026976508780085344) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 900827138058944536) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296204436) (lf 1008923973604081750) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531287650685304852) (lf 8265042151815214858270) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566549) (lf 8781289767206029213708) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020867438799912972) (lf 900806796221415454) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 95509714830349899516968988) (lf 9150287705672744402968) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451359) (lf 8265042159511796252716) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523849825) (lf 87970862596116) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 123708011454617) (lf 954870335063883822) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768159698950) (lf 9297870667660967264284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 9298194943326812946490) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027071631) (lf 3506535) (lf 14027071631) (lf 14027071631)) (node (lf 3959808045) (lf 963877535526600768) (lf 3959808045) (lf 3959808045)) (node (lf 7449731143) (lf 9298122869240100470812) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 7305541231908302716936) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330320810210796666888) (lf 1143997877564981272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639541) (lf 1080987065200279648) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 8264916056523206393896) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 114358605185036) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413179532) (lf 1144001176099864606) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472861) (lf 8486258962213521129496) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 9298185928430976794668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8120967233) (lf 108861583835156) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 114362497499206) (lf 13355786375)) (node (lf 55528894308389) (lf 837768496066019380) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 7822194192156302082076) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 9150611986836148224064) (lf 16712081577) (lf 16712081577))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 954873085252239432) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9298275991627431346204) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 90169080578056) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12416458905) (lf 900805696709787676) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405299277976) (lf 1144039659006836836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101239449) (lf 8855301938875533361192) (lf 15101239449) (lf 15101239449)) (node (lf 17114816731) (lf 81373390077966) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 1008898684836642856) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 9150395792063801491480) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 8855446057362144362542) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 114359544709146) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 107762877497376) (lf 1335429)) (node (lf 35736342749209) (lf 864785695783780396) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 8412724187497681911832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676963) (lf 9371810779537410097204) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155211) (lf 3178833) (lf 129754989428796) (lf 1155211)) (node (lf 6912548903) (lf 1135014320561684532) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 8264952078723155656732) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 9372062992111659581512) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 878294296514854936) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363464596172608667668) (lf 1026937272601968724) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6107586579) (lf 8412526032412612132894) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 8781541966586139164680) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 756691608145297438) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 1144052856904466556) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 6862999537914772619308) (lf 14967070931) (lf 14967070931)) (node (lf 8523604031) (lf 129751902421006) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 108862657576996) (lf 4630585349)) (node (lf 123705863954585) (lf 1135001673426501676) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 9372080980121890029592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1612349146651181126) (lf 8486403096093294919738) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 1216014783430647814) (lf 3162463) (lf 122059750096976) (lf 1216014783430647814)) (node (lf 1333088032240467976) (lf 1080971125435793466) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8634058124478226382986) (lf 8412580074508629049372) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 9150621013826612281444) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 1008889888743620632) (lf 14429659287) (lf 14429659287)) (node (lf 1396149973103722518) (lf 1080981567642140758) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295916693) (lf 9298122870339612098590) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 8191020978444014092300) (lf 7852433461) (lf 7852433461))) (node (node (lf 86322065875085) (lf 963877533244899358) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 6641539518842936737816) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 7896161321232462676012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523817025) (lf 90169885884436) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 8781587017975575740452) (lf 13221798021)) (node (lf 303139) (lf 1026916381881040942) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 6641584557038233780252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081639) (lf 9298276008120105762874) (lf 16712081639) (lf 16712081639))) (node (node (lf 14027071625) (lf 3309933) (lf 14027071625) (lf 14027071625)) (node (lf 1417261) (lf 1026927930309902400) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 9150593952646429409308) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 78074452492296) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428900450345582600) (lf 756690508633669660) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 1135030260728823904) (lf 3825541145) (lf 3825541145)) (node (lf 15101255893) (lf 6641611585233067819048) (lf 15101255893) (lf 15101255893)) (node (lf 2039993) (lf 130851279847436) (lf 2039993) (lf 2039993))) (node (node (lf 18144022421519) (lf 783718703467708456) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905906333) (lf 8264916047727113371672) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 9372026947921477763116) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195139) (lf 122055723565076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 130855172161606) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 900818890849321012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 9150359765465805717532) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664420122792) (lf 9372026958916594040896) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 129753983254668) (lf 1026930675532202056) (lf 129753983254668) (lf 129753983254668)) (node (lf 1513271052884099144) (lf 7084306415907579953182) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7584211053) (lf 8707601867903835865096) (lf 7584211053) (lf 7584211053))) (node (node (lf 17044376608787) (lf 963856091493089308) (lf 17044376608787) (lf 17044376608787)) (node (lf 138001394393243) (lf 1117019164512288870) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950537) (lf 9150485872852442087464) (lf 16711950537) (lf 16711950537)) (node (lf 9372081034554964132026) (lf 87970459942926) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076311) (lf 1035920282600914984) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 7896044216647034552344) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 9150620984139798331438) (lf 15369789603) (lf 15369789603)) (node (lf 3178765) (lf 103364428267546) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 129753110380576) (lf 1335431)) (node (lf 53328528777241) (lf 954857688331354156) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 125909316706469) (lf 9298167918430513791028) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 147336437276676) (lf 3342673) (lf 114362363281476) (lf 147336437276676)) (node (lf 11745435815) (lf 878307492936286266) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 9297969746852769595420) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 9298185950421209350228) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822122132367603810436) (lf 878297595049787416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 1080980468130512980) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 7379535385880762466334) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8781587002582412951560) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 783713205909569566) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 6420169582758764707864) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 7822257251347178405932) (lf 16846119067) (lf 16846119067)) (node (lf 140203773386943) (lf 7231817312605183361044) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 129753378816036) (lf 2483200005)) (node (lf 10805813401) (lf 810743599766863918) (lf 10805813401) (lf 10805813401)) (node (lf 8412634141899923931268) (lf 6862900449926877265948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 8412724206189379584058) (lf 16040911075) (lf 16040911075))) (node (node (lf 11745353871) (lf 3375461) (lf 130856782774366) (lf 11745353871)) (node (lf 92919941079177) (lf 1135014320964337722) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480325) (lf 9298023790048298139676) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 9298276032309361573990) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 1035911486507892760) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 1135024763170685014) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 8486529181489698734110) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 87970325725196) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914654638229) (lf 1026927928028200990) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 7895918115857467949080) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 8265105209906579554348) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389599345) (lf 129752305074196) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 107764756545596) (lf 2617319431)) (node (lf 15235063971) (lf 1080959577409585198) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8486258964412544385052) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503794345) (lf 9298059838636526469184) (lf 15503794345) (lf 15503794345))) (node (node (lf 114359947870348) (lf 3482023) (lf 114359947870348) (lf 114359947870348)) (node (lf 4094009357) (lf 1080971125838446656) (lf 4094009357) (lf 4094009357)) (node (lf 14027448463) (lf 9150611967044938924060) (lf 14027448463) (lf 14027448463)) (node (lf 132507192058031) (lf 81372987424776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780631) (lf 783712101566103580) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1035953267949748324) (lf 12416622761) (lf 12416622761)) (node (lf 15101255881) (lf 6862999535715749363752) (lf 15101255881) (lf 15101255881)) (node (lf 8389615675) (lf 108861046964236) (lf 8389615675) (lf 8389615675))) (node (node (lf 86440483642843358226989070) (lf 837761898996252712) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9298010295745849426076) (lf 6862972505321892069400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689952801) (lf 8486313017503677579310) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 1818718) (lf 40134926082057)) (node (lf 99517413531813) (lf 963869285632622644) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 6862972507520915324956) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664285675688) (lf 9371900862525073948744) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154436111) (lf 1080973871060746312) (lf 3154436111) (lf 3154436111)) (node (lf 15101206733) (lf 7895981169550786134046) (lf 15101206733) (lf 15101206733)) (node (lf 16175194349) (lf 122054918258696) (lf 16175194349) (lf 16175194349))) (node (node (lf 50031738740763) (lf 1026906486276390940) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 1144040762276560998) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1117015867253227720) (lf 8486511172588747358248) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389500989) (lf 107761669537806) (lf 8389500989) (lf 8389500989))) (node (node (lf 122606218043535) (lf 1116985075893731368) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 9150422813661565763608) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 7084387492795500675124) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 8191237158922709663770) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 114359544709146) (lf 155655)) (node (lf 8191210140627843104910) (lf 1144021519011135528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 9150449835259330035736) (lf 1581121) (lf 1581121)) (node (lf 64328745918501) (lf 8412553066105004310580) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9740205152083657170948) (lf 3211591) (lf 130857722298476) (lf 9740205152083657170948)) (node (lf 8412526040113757855906) (lf 1035926879670681652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 8486285986010308657180) (lf 13490495625) (lf 13490495625)) (node (lf 8255299691) (lf 9371954905720602493000) (lf 8255299691) (lf 8255299691))) (node (node (lf 83417800140907063963435012) (lf 3309953) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465350049934) (lf 1135017070347386952) (lf 104465350049934) (lf 104465350049934)) (node (lf 16175079633) (lf 9371720695450234617886) (lf 16175079633) (lf 16175079633)) (node (lf 1007733) (lf 7674728314962298044424) (lf 1007733) (lf 1007733))) (node (node (lf 6862900449933387776138) (lf 1080971123422527516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 1144046256076603504) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867118911640) (lf 8486529186987256873000) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1139548161054703804) (lf 129751902421006) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3391773) (lf 108862389141536) (lf 1335443)) (node (lf 10625756967207516225560) (lf 1026915282369413164) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 9150620972045170425880) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 9298276004821570879540) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611119757) (lf 3359063) (lf 114362497499206) (lf 11611119757)) (node (lf 15503581351) (lf 1008908580441292858) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 8486340029205837201436) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 9298185957018279116896) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237015) (lf 864774700667502616) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 1135023667417153620) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9297996769550045495326) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 8781650052977196253192) (lf 8121131093) (lf 8121131093))) (node (node (lf 85835946946058649289785356) (lf 878304192522305566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 8264843990133075312664) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 9150449846254446313516) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555359906676926) (lf 6051252713483388846100) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3522857) (lf 8191201135623248773156) (lf 11074084997)) (node (lf 123708011454621) (lf 900815592314437678) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848834) (lf 8486213928416270598172) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 9150611983537613340730) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026924173) (lf 3359079) (lf 14026924173) (lf 14026924173)) (node (lf 11342749833) (lf 954868683447631936) (lf 11342749833) (lf 11342749833)) (node (lf 7449747535) (lf 9298113862040845713436) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 5682227753418909384712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 1026943873429831776) (lf 4362543157) (lf 4362543157)) (node (lf 1540278906820018198) (lf 9372026940224896368670) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829))) (node (node (lf 846764701413228692) (lf 1116999920575774750) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472885) (lf 9297870665461944008728) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579599) (lf 9150593961442522431532) (lf 140202699579599) (lf 140202699579599)) (node (lf 8389402689) (lf 107762072190996) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 122058944790596) (lf 9597689991)) (node (lf 55528894275619) (lf 1135014320159031342) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142154248) (lf 6862963500321660567580) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16711983273) (lf 9298167925027583557696) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570207763) (lf 3539315) (lf 5570207763) (lf 5570207763)) (node (lf 59927477723149) (lf 1144019867797536832) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 9150666010240467468316) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 8707556831907562078216) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876937) (lf 878304192388087836) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 1117018065000661092) (lf 16711688377) (lf 16711688377)) (node (lf 16711868569) (lf 9150422822457658785832) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 5682263785514463297550) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282395) (lf 954870334661230632) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 8264952076524132401176) (lf 4362592287) (lf 4362592287)) (node (lf 123710025113761) (lf 9298113871936450363438) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 8707601877799440515098) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 90170691190816) (lf 1106053)) (node (lf 18144022470681) (lf 878300894926897196) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557171361) (lf 8855337958876459368472) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604257418382426148) (lf 8855301945472603127860) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 13490135177) (lf 3162443) (lf 108864268189756) (lf 13490135177)) (node (lf 8412526040113757855876) (lf 1116991672963498036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646729) (lf 6862999529118679597084) (lf 1646729) (lf 1646729)) (node (lf 16846266603) (lf 9298239987019668127816) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 711652313336627224) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 963886881576763476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107603027) (lf 7822230222052832739358) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 108860778528776) (lf 1007699) (lf 1007699))) (node (node (lf 8043618172539877081226) (lf 1135014318951071772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 1144050654123114616) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107586587) (lf 9298275998224501112872) (lf 6107586587) (lf 6107586587)) (node (lf 2089087) (lf 8191237152325639897102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3440927) (lf 129753110380576) (lf 872488965)) (node (lf 123705863954589) (lf 1080971124496269356) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 9372026936926361485336) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705543946405) (lf 9298023806540972556346) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 25840603750407) (lf 3490135) (lf 129755660517446) (lf 25840603750407)) (node (lf 22542605918217) (lf 1035930178205564986) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 9371783744745506291740) (lf 1925339) (lf 1925339)) (node (lf 139104396091565) (lf 9298276029010826690656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893331) (lf 954846693215076376) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319459988) (lf 1008923977362178134) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12544308434414017740820) (lf 9371846796239801221150) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 81373255860236) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223397525) (lf 954849991749959710) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557187765) (lf 9297861658262689251352) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 9150485875051465343020) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849793) (lf 8191075026037589147668) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 107763145932836) (lf 13221601413)) (node (lf 15101075617) (lf 963865987097739310) (lf 15101075617) (lf 15101075617)) (node (lf 127008023044231) (lf 9371657643955939688476) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175128805) (lf 9150666026733141884986) (lf 16175128805) (lf 16175128805))) (node (node (lf 10805682313) (lf 3539303) (lf 10805682313) (lf 10805682313)) (node (lf 3959808035) (lf 1008911878976176192) (lf 3959808035) (lf 3959808035)) (node (lf 5302181903) (lf 9371909845535072895004) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567834702) (lf 7674476113383164837896) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10330428900450345598996) (lf 1144021517937393688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 1080987068958376032) (lf 4362543145) (lf 4362543145)) (node (lf 14967038151) (lf 9150359772062875484200) (lf 14967038151) (lf 14967038151)) (node (lf 206716307144760) (lf 1146892) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 9150341748868272947224) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 9371972904725949218860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 7584096321) (lf 8781541973183208931348) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 10134610055) (lf 3309885) (lf 1622086) (lf 10134610055)) (node (lf 55528894341157) (lf 878304193998700596) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 8264916049926136627228) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174882985) (lf 9371972915721065496640) (lf 16174882985) (lf 16174882985))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 963880284506996808) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 9372062967922403770396) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 7231862342004387381256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393353) (lf 900827138327379996) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 1144039662764933220) (lf 1531963) (lf 1531963)) (node (lf 16711852233) (lf 9298023796645367906344) (lf 16711852233) (lf 16711852233)) (node (lf 17114816699) (lf 8781316789903305113614) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282383) (lf 1008913530189774888) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 9297969744653746339864) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8486529190285791756334) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 1261594) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 108862389141536) (lf 1597573)) (node (lf 53328528793625) (lf 878307491996762156) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624304800) (lf 8486511163792654336024) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369789637) (lf 9371846808334429126708) (lf 15369789637) (lf 15369789637))) (node (node (lf 1171595) (lf 3211601) (lf 108864805060676) (lf 1171595)) (node (lf 6912532515) (lf 1144013270727770164) (lf 6912532515) (lf 6912532515)) (node (lf 1486246157188972610) (lf 8412526031313100505116) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68727060930661) (lf 9372081006510169096264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 774702708119928856) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950966136868) (lf 1026937276360065108) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14430150867) (lf 8486313008707584557086) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 114358336749576) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 878294296917508126) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 5829873772398985314328) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 7084360466799689891884) (lf 16846151899) (lf 16846151899)) (node (lf 69826438225983) (lf 5903651739295679725588) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409392645) (lf 3277089) (lf 114360215797796) (lf 1409392645)) (node (lf 12953329823) (lf 1135014320024813612) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 6198817663272125448220) (lf 125908377247941) (lf 125908377247941)) (node (lf 1612349146651181094) (lf 9150485882748046737466) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 1216014783430770703) (lf 3277151) (lf 129756331606096) (lf 1216014783430770703)) (node (lf 10920724715757726105608) (lf 1116994971498381370) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027432133) (lf 8486367050803601473564) (lf 14027432133) (lf 14027432133)) (node (lf 139104127393965) (lf 9150666049822886068324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1080981571400237142) (lf 1564857) (lf 1564857)) (node (lf 117112149942421) (lf 8412724190796216795166) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980582645) (lf 5903651734897633214476) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386186389) (lf 1008893187278503966) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665325) (lf 6862900447727854010392) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424395685918) (lf 9150539918246993887276) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523751521) (lf 107762072190996) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1105927) (lf 3506485) (lf 122056797306916) (lf 1105927)) (node (lf 319523) (lf 1026927929101942830) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 6862945485923151052828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128777) (lf 8265042170506912530496) (lf 16175128777) (lf 16175128777))) (node (node (lf 87970460827784) (lf 3211631) (lf 87970460827784) (lf 87970460827784)) (node (lf 4094009381) (lf 1035933476740448320) (lf 4094009381) (lf 4094009381)) (node (lf 14027448519) (lf 9298167905236374257692) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 5682263782215928414216) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954929301) (lf 878294296783290396) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639529) (lf 1135030264486920288) (lf 8120639529) (lf 8120639529)) (node (lf 14430150857) (lf 6862972514117985091624) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 103363488743436) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 878297596123529256) (lf 52229017165839) (lf 52229017165839)) (node (lf 7084401006900703232156) (lf 9150359763266782461976) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 9298276000423524368428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227907) (lf 129752305074196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 1704016) (lf 13356032135)) (node (lf 88255274414894044227608580) (lf 900827139937992756) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646791) (lf 9297933718055750565916) (lf 1646791) (lf 1646791)) (node (lf 1080990369708572840) (lf 9298276011418640646208) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 15944596496403) (lf 3539321) (lf 15944596496403) (lf 15944596496403)) (node (lf 129754989961356) (lf 1026930679290298440) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271053890756686) (lf 8486258965512056012830) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 107761266884616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 32437673631771) (lf 963877533110681628) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 1135033559263707238) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101141145) (lf 9298059825442386935848) (lf 15101141145) (lf 15101141145)) (node (lf 2072701) (lf 7231844330904412749838) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1035935127954047016) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 8264979098121896673304) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 9298194936729743179822) (lf 15772475619) (lf 15772475619)) (node (lf 3195149) (lf 8191201130125690634266) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 130852622024736) (lf 1597575)) (node (lf 53330676293657) (lf 954870334929666092) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 9371954879332323426328) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9150620987438333214772) (lf 16443613413) (lf 16443613413))) (node (node (lf 147337511018500) (lf 3375445) (lf 122058944790596) (lf 147337511018500)) (node (lf 15503532199) (lf 900822189384204346) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 7084387479601361141788) (lf 1925325) (lf 1925325)) (node (lf 13429734148749317144620) (lf 9298276022413756923988) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309074) (lf 810731505138958360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1080980471888609364) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 8264979101420431556638) (lf 14430134419) (lf 14430134419)) (node (lf 137455329886418) (lf 122054918258696) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 18143888187405) (lf 878297595452440606) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 6641530511643681980440) (lf 35738221912093) (lf 35738221912093)) (node (lf 1126021967331868826) (lf 9150422824656682041388) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204511707358) (lf 7674539170375017906196) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 4630683653) (lf 3375401) (lf 130852890460196) (lf 4630683653)) (node (lf 106113677893785) (lf 878300895061114926) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670170696942895236) (lf 7084261378811794538524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007367) (lf 8486511182484352008250) (lf 15504007367) (lf 15504007367))) (node (node (lf 13892837519) (lf 3391845) (lf 130857722298476) (lf 13892837519)) (node (lf 11342766245) (lf 1144016569262653498) (lf 11342766245) (lf 11342766245)) (node (lf 13758931085) (lf 8855337961075482624028) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 9298276037806919712880) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 1035935126880305176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 1135024766928781398) (lf 1564823) (lf 1564823)) (node (lf 1098995421161226388) (lf 9150611968144450551838) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 6936696424625011425292) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1035935127282958366) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 8264852997332330070040) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862863) (lf 9150548925446248644652) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389599329) (lf 130851816718356) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 1540156) (lf 4764803079)) (node (lf 15235080355) (lf 1080971124630487086) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 9150341751067296202780) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 9371846814931498893376) (lf 16712081637) (lf 16712081637))) (node (node (lf 114359947870344) (lf 3359091) (lf 114359947870344) (lf 114359947870344)) (node (lf 7315365933) (lf 1116998270033264704) (lf 7315365933) (lf 7315365933)) (node (lf 14966972615) (lf 9298185919634883772444) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 5903651732698609958920) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893321) (lf 878297595318222876) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1035953271707844708) (lf 12416622745) (lf 12416622745)) (node (lf 16711950551) (lf 8486313014205142695976) (lf 16711950551) (lf 16711950551)) (node (lf 8523833435) (lf 8781541968785162420236) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550798358) (lf 864783496760524840) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808193998979228) (lf 8264925054926368129048) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338081) (lf 8412553062806469427246) (lf 6510338081) (lf 6510338081)) (node (lf 3326211) (lf 87971265249306) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3227973) (lf 1933420) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 1008905281906409524) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 7379481341585722294300) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 9371909869724328706120) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243471) (lf 1080973874818842696) (lf 4228243471) (lf 4228243471)) (node (lf 16174948557) (lf 8264916051025648255006) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107217) (lf 129751499767816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50031738707987) (lf 1026927927893983260) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451571470490) (lf 1117024658312331376) (lf 137451571470490) (lf 137451571470490)) (node (lf 1008923978503880856) (lf 8855446054063609479208) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020088513050675347516) (lf 108861181181966) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122608365592719) (lf 1116999921246863400) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 9297996766251510611992) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520133) (lf 7379535397975390371892) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326221) (lf 8781532969282489057306) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3293455) (lf 122056126218266) (lf 286727)) (node (lf 8191210140627843072142) (lf 783720902490964012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575905) (lf 9298023787849274884120) (lf 4362575905) (lf 4362575905)) (node (lf 59930162274341) (lf 8486340042399976734772) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10268778631) (lf 3227975) (lf 7305793462074738245692) (lf 10268778631)) (node (lf 8412490009117514285188) (lf 1035935128759353396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 9150368772665060474908) (lf 1712329) (lf 1712329)) (node (lf 909419) (lf 9371972920119112007752) (lf 909419) (lf 909419))) (node (node (lf 83418980732527781374738436) (lf 702645114081869848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130854635823270) (lf 1144024265844047944) (lf 130854635823270) (lf 130854635823270)) (node (lf 8855446076609906966728) (lf 7895990176750040891422) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958563) (lf 107761266884616) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 1116978478823964700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 1144046259834699888) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 9298185926231953539112) (lf 1794139) (lf 1794139)) (node (lf 139105000128700) (lf 130851414065166) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1597587) (lf 3490077) (lf 8707755003485306273824) (lf 1597587)) (node (lf 10625756967207516209176) (lf 1026927928967725100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 9298194924635115274264) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9372062981116543303732) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758734477) (lf 3408215) (lf 8191291226307494019142) (lf 13758734477)) (node (lf 15503515783) (lf 1008913531397734458) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 8855274910680699322396) (lf 1695883) (lf 1695883)) (node (lf 139104127639725) (lf 9150666047623862812768) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675520925860) (lf 1144030862913814612) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531287650685304900) (lf 7379562407478526738462) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131061) (lf 78074720927756) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020867438799962132) (lf 864777999202385950) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 8412417942723020161048) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 9298023798844391161900) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849849) (lf 87970862596116) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 8707709969688055742500) (lf 13221568645)) (node (lf 12953329817) (lf 900827139535339566) (lf 12953329817) (lf 12953329817)) (node (lf 98530627489893313900199942) (lf 8855148809891132719132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 9298185936127558189114) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805698697) (lf 3408231) (lf 10805698697) (lf 10805698697)) (node (lf 12416524425) (lf 954870336271843392) (lf 12416524425) (lf 12416524425)) (node (lf 5436465167) (lf 8265105201110486532124) (lf 5436465167) (lf 5436465167)) (node (lf 62129856897071) (lf 6051162634893771505672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31338296188937) (lf 1134990678310223896) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639465) (lf 1035951068926492768) (lf 3825639465) (lf 3825639465)) (node (lf 1540282755446259734) (lf 9298275992726942973982) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16443416757) (lf 107761535320076) (lf 16443416757) (lf 16443416757))) (node (node (lf 846764701413228684) (lf 1134993976845107230) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557073053) (lf 6641584554839210524696) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579551) (lf 9371954890327439704108) (lf 140202699579551) (lf 140202699579551)) (node (lf 8121098337) (lf 8191237155624174780436) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 129755526299716) (lf 10134560903)) (node (lf 29140078370853) (lf 1144009972192886830) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477224663142137864) (lf 7084324429206577840156) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15369576617) (lf 9371954901322555981888) (lf 15369576617) (lf 15369576617))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 1144021520621748288) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 9298239962830412316700) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 87970057289736) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416393365) (lf 864776899690758172) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 1135032459752079460) (lf 12416524441) (lf 12416524441)) (node (lf 15101239497) (lf 9297996775047603634216) (lf 15101239497) (lf 15101239497)) (node (lf 16980598971) (lf 5903624714399380570126) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326811) (lf 963862688562855976) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 8412526029114077249560) (lf 8523358271) (lf 8523358271)) (node (lf 15101206689) (lf 8412724199592309817390) (lf 15101206689) (lf 15101206689)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 90170691190816) (lf 1138821)) (node (lf 35736342749213) (lf 837764098019508268) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118368) (lf 9371846792941266337816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 9150449850652492824628) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 13490266249) (lf 3195211) (lf 114361826410556) (lf 13490266249)) (node (lf 1368103) (lf 1116999922052169780) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 7084360458003596869660) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 9372026963314640552008) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516339658901) (lf 711652308504789016) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 1008922874092453972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 7896017198347805163550) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 1144000076588236828) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 1144050657881211000) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255135771) (lf 9372062974519473537064) (lf 8255135771) (lf 8255135771)) (node (lf 8523735135) (lf 108861181181966) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 103365099356196) (lf 1409359877)) (node (lf 10805829785) (lf 1116987274916986924) (lf 10805829785) (lf 10805829785)) (node (lf 11953868501719538221060) (lf 9298275989428408090648) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074083391570215076) (lf 9371810782835944980538) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1215997190170861574) (lf 3539287) (lf 130855172161606) (lf 1215997190170861574)) (node (lf 31338833158153) (lf 1035935129162006586) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794187) (lf 7379562406379015110684) (lf 1794187) (lf 1794187)) (node (lf 132507057627309) (lf 9372063005305799114848) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 1026938372113596502) (lf 466967) (lf 466967)) (node (lf 1531287650685190164) (lf 8265105202209998159902) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7852564565) (lf 7231790286609372577804) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521223397517) (lf 954870333990141982) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557187757) (lf 6198817661073102192664) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 9298059827641410191404) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523817073) (lf 90169885884436) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 114360215797796) (lf 11074183301)) (node (lf 8265006124671624773784) (lf 1008901983371526190) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466157489772093634) (lf 6346436651858344083484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711999717) (lf 9298239979323086733370) (lf 16711999717) (lf 16711999717))) (node (node (lf 14026907785) (lf 3195245) (lf 14026907785) (lf 14026907785)) (node (lf 1342130966160048162) (lf 1008913531800387648) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 8486511165991677591580) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 76974940848136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 711654512359882780) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1117015862219309152) (lf 4362543129) (lf 4362543129)) (node (lf 14967038103) (lf 9297933724652820332584) (lf 14967038103) (lf 14967038103)) (node (lf 2040053) (lf 122055186694156) (lf 2040053) (lf 2040053))) (node (node (lf 18144022454287) (lf 774711504212951080) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 9297915701458217795608) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 9150666019036560490540) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14167666970339222224960) (lf 114359142055956) (lf 14167666970339222224960) (lf 14167666970339222224960)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 122059079008326) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 864790093830291508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14027399367) (lf 8412490002516081475612) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 9150666030031676768320) (lf 16711753897) (lf 16711753897))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 103365704188044) (lf 1008916277022687304) (lf 103365704188044) (lf 103365704188044)) (node (lf 12396716473473078771784) (lf 6641584558137745408030) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9372022478413690945710) (lf 7305649318299359805448) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6789122479188201341064) (lf 954848892238331932) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751533025091610) (lf 1080990367493259366) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14295834777) (lf 9371810772940340330536) (lf 14295834777) (lf 14295834777)) (node (lf 16846250171) (lf 84671925010446) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326799) (lf 1026913083346157608) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 7379535382582227583000) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 9150611976940543574062) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 1310752) (lf 1138823)) (node (lf 53330676293663) (lf 900814492802809900) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272032) (lf 8855446045267516456984) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789605) (lf 9298122882434240004148) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3244369) (lf 8191246189211708604484) (lf 1269899)) (node (lf 6912598055) (lf 1144021519816441908) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 8486313007608072929308) (lf 1695949) (lf 1695949)) (node (lf 62129722662957) (lf 8855446078252865290324) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 878296495538143256) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950966136852) (lf 1035944471856726100) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698586323) (lf 9150395795362336374814) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8191291192222633558024) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 774706006654812190) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 6198808653873847435288) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070875) (lf 9297969755648862617644) (lf 14967070875) (lf 14967070875)) (node (lf 14093884496544365527102) (lf 6051225691885624573972) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3326241) (lf 1343524) (lf 2483134469)) (node (lf 15100813471) (lf 1144008872681259052) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 6420178592157042720796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1612345298024710182) (lf 9371846811632964010042) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 130855843250256) (lf 9961593105864873598982)) (node (lf 1333096278779019272) (lf 1116999922454822970) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15906513101) (lf 8855301932278463594524) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167116) (lf 9298276031209849946212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 1026904287253135384) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 1117010364661170262) (lf 1515687) (lf 1515687)) (node (lf 16443416773) (lf 8486511167091189219358) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 84671790792716) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 1008913529518686238) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 7379409281792660979736) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862875) (lf 9298113870836938735660) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523751489) (lf 114359142055956) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 129753378816036) (lf 1006706695)) (node (lf 811043) (lf 1035923581135798318) (lf 811043) (lf 811043)) (node (lf 8486466157489704943750) (lf 7084306414808068325404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128745) (lf 8855337980866691924032) (lf 16175128745) (lf 16175128745))) (node (node (lf 936836692953890952) (lf 3285391) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3020201997) (lf 1035935129564659776) (lf 3020201997) (lf 3020201997)) (node (lf 14966989007) (lf 9371954881531346681884) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735783) (lf 7231790284410349322248) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84122774184073) (lf 774704907143184412) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 1144037459983581280) (lf 8120639513) (lf 8120639513)) (node (lf 16711868629) (lf 9150368779262130241576) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 107761535320076) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 9297933715856727310360) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 9372062976718496792620) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 130851816718356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 122059750096976) (lf 7305658333200028598407)) (node (lf 99517413499043) (lf 954862086377865268) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512009) (lf 9371720694350722990108) (lf 13490512009) (lf 13490512009)) (node (lf 1117019166727536808) (lf 9372062987713613070400) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877763625100) (lf 1035937874786959432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948559) (lf 9150341752166807830558) (lf 16174948559) (lf 16174948559)) (node (lf 7584211025) (lf 108860778528776) (lf 7584211025) (lf 7584211025))) (node (node (lf 32437539397651) (lf 1008892087766876188) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466222637210) (lf 1135033563021803622) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711950489) (lf 9371846801737359360040) (lf 16711950489) (lf 16711950489)) (node (lf 8389615725) (lf 90169483231246) (lf 8389615725) (lf 8389615725))) (node (node (lf 122606218076303) (lf 1080956278874701864) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8412553050711841521688) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 9150666020136072118318) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3162395) (lf 103364830920736) (lf 1204363)) (node (lf 10625612834976808796184) (lf 963877534184423468) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 680003) (lf 8486529178191163850776) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 9150666023434607001652) (lf 15906676933) (lf 15906676933))) (node (node (lf 147337511141389) (lf 3391829) (lf 129755526299716) (lf 147337511141389)) (node (lf 11745419427) (lf 900827140340645946) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 7379535384781250838556) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314407980) (lf 8855446079352376918102) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1117009265149542484) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 8412553054010376405022) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 810734803673841694) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 6862891440528599253016) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 9297996777246626889772) (lf 1826911) (lf 1826911)) (node (lf 140204511707326) (lf 84672327663636) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 4630814725) (lf 3408169) (lf 7231970443788607258660) (lf 4630814725)) (node (lf 123705863938201) (lf 837765197531136046) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 7895918118056491204636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 8855446063959214129210) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600842271574514024582) (lf 3457381) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11342766217) (lf 1144021520219095098) (lf 11342766217) (lf 11342766217)) (node (lf 15906480269) (lf 9298059818845317169180) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 9372063014101892137072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 1080947482781679640) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1144031962425442390) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 9150620975343705309214) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 87970325725196) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 1080950781316562974) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 8412426949922274918424) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 9371909854331165917228) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389599297) (lf 7305757411287486660628) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1543626759) (lf 3473719) (lf 129754989428796) (lf 1543626759)) (node (lf 124255955353763) (lf 1116988374428614702) (lf 124255955353763) (lf 124255955353763)) (node (lf 44535120453641) (lf 9297915703657241051164) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175112393) (lf 9371900858127027437632) (lf 16175112393) (lf 16175112393))) (node (node (lf 114359947853960) (lf 3391859) (lf 114359947853960) (lf 114359947853960)) (node (lf 7315234829) (lf 1116999922857476160) (lf 7315234829) (lf 7315234829)) (node (lf 16040714439) (lf 8855473069064303984668) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 84671522357256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954912905) (lf 810733704162213916) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 1080989264223535204) (lf 16711622837) (lf 16711622837)) (node (lf 15101255833) (lf 9150395800859894513704) (lf 15101255833) (lf 15101255833)) (node (lf 8523833403) (lf 114358605185036) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 878307491728326696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9150368770466037219352) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 9150422825756193669166) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 87971265249306) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 1949806) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 7822203199355556839452) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 8855446071655795523656) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029701) (lf 3539325) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449468943) (lf 1117002668079775816) (lf 7449468943) (lf 7449468943)) (node (lf 132506252353737) (lf 8412490003615593103390) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 130851011411976) (lf 16175194321) (lf 16175194321))) (node (node (lf 10404368998033204142098) (lf 1035913685531148316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705688218) (lf 1117024662070427760) (lf 137451705688218) (lf 137451705688218)) (node (lf 1117015867253227672) (lf 9150593959243499175976) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139105067180221) (lf 114358739402766) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7010483411371519295630) (lf 1134999474403246120) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 7379562404179991855128) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 7822257255745224917044) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162383) (lf 108861986488346) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p33825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412a8b8c50b0fca228429548338fea23e441949fb880627ea503c987151a025c8b883a7071a281a8b8c987151a007c0078943023203ec7e0516f8e821e1a8b6c7610f0d412e04b8093209545ae04b80931e7e3eac0cb8fdea2d30fdc20b481791de205a8b3c3f106ed45963a383c50f0d458e0798261065527ee04b8095027227ea8b0c3590e8e008400783c5064e1e2c35486ad050d457e45588c991b623228aed1570299456e409814c91bb1fa446e8710a2b33b2c4095157902a455647e884e84130ce419a8097012a07fc2f18208a2a71db43d051518fd22164199514f9206231288cc021002e1e7c3d086df0dae153c88c514d829a452e19990e3102543ae87590d4a293025404985e10bc6035a766cecd1f45451e3e687b515c945165338a3705962af28a1c3cb038d450652782cb144144fe3b0871ca23f005c007911e95df2cac5a3844315dd440e25784a7012e02540118021002e003c2e69103046207fa89ec643068144b63a2832a90e321c420442b3a25a0acc00b800f2277123489bc16901210ace1599136a27315942e65137812a024c06c51358122035a896c2b3224b025404980da94bf2b743e68b4e85670acc37884a7093e121c28385e70bc2449433c867b226a44dc56e87c317121d8439e879d0f061e8437186b307fa297c8968a2ea26f02540498017001e0fdc8769122a26b0acc3788487224a19e433d85ef094e127c28385e70962008c00b8b8d0f6e2b74898855f06c6114420b833b07e61bac3255133850618ba898c0950126005c0079122a24b1bc424384a7093e141c2f380950126005c00785772247024406a511985520d02825cf9f1d9b3cc4762c1931f55294e0c8819d1d8929262218fcc944b1f9440d4a079712106455a49fb8b8e0822445c76d0e39210e421826904ce2a02421ca2504d6282a185cad104d2284a159cecd2232025c04a80932246121c37f82b300f20c2c4fd8aff00f6141406a8943169e091c117823b15ba44144e189870f8a2e243b0879f07fa2ad4233c1751fd90c2e37f84870cba194c00b84a708a6127c007802308760c2a232c7610f050ede49989470f8a2492185c095061629147c082ff20fd0c2e831845d20d90ace89186ff0e02121c0498021001e44941db87530cba1d3c18582f505e6098414483c1079e0acc4ee89ff0f8a14144f542b389d6005c0078a070522292404885050aca15c452982b310861f94445846516061f14577446588ca119c77a844316b610b458b4ef5965e10b45854a53893e003c011843b002e129c2298ac115aa2b445648ac5149b110c21690949493025476882ff1dfd281e5208a630f8a1414527430b893e003c011843b002e129c2298021050e3bd452289d314ae294c5038269061602442b28571149a2924221842d20953bd60078021050e3bd489489ce9deb003c0108287093e008c21d80952252289477a8f7705fe40f277ad12904d6282c19591311dea181c77e5131802e003c895c165012144a60499128876f44948918701090e13ac04989fb16e22bfc33b8a5f052244ac51783b7225344a4897c2d721a30b647a843b794be28bc04b8021001e0a0c1db82cb156a0ddc20c90cf07e22e245c687ad15b90ede5178a5f21a2261c1db912ca1a328bc52f818f225e434456e83ad225943465c48097080a1eb41ec8b8d0eda4342897ca5f077244b61658ab4a257024c17a82f30702098413f8a8d068e0ad441f88430fbe1f94427888b062a0c4c232872d0e66110c5c48b1f166e0f4c2ac898701f6250a892d1230e02194c326912b224a14145a7512b96c627ec010800f050e28bc13491298126449e81d82df1e8144960498021001e0bd4179828907820f3c56e87c51711448600b800f223a4482766cecd22321bfc891d11d012a024c00b800f2243036488fc48d0121447604a809301b205a406d5119894e127c04a8093002e003c5be9119223a02442bb81690a0e036a88ec4a7093e025404980d501b2179c2835119812a024c2469118a23723144818812a233121c06c511784d20ac288ac8c5120620f2779c7b915b13b3604a83089d97240c4524ec98ec21e7a763cecd1d92116c765430b81263b1c16f8ef286130c2419d830aa2270964154481191ae2042888c1e503c20d023c5c78b0e261e2220cc76706f9105620c83350829443e7338eab0f923aba886ce6f1d7a1eb475f510b87ee1e82884c54d08a12346468887d91ce21f2865c04d2195441e477885c88a710942295105971a2d3c3dc8adca20704bc09685cd095e00aa3ebc09d0fee1f5c43e8430a203106c3038430a1ff106c303803f0861212e150829f0dd11f6e3ed884aa1fb1a2425950fb807e106c218827310fe20ee45b883aa1f3164c38e50f787fe0d0287ac6fd0d121aea423c8f9108d43ce05990d7a1ae211a878c597096509c601b8271013943be38086baa1db0d8c20b50eb8e22229c874c8fd11bd220e47b8882a1cf1a0434e50e586662134871c90310b1438603080b2a1bf100c3b090d2a1bb1fcc86dc8f70ffd207e47b881ea1b3208486bc8f9100120e646988b70ff509c613887f711ce20e286ac50b0a85434e2df87a0a1a30ff41bf50cf87fa1db41bd50cd89ce02fa865c4bd0875432637190c7854a192a862c55102661612861c5ed0c1943061a2826d072e0c5285fc5ed0c69) (ReplayFast.packedGroup 6 0x27744ed89d3132627cc1f08213052e0ccc42c87e91026459e8f58150939f475437887610eea0fdc8d291d323e247d44e7916713b547d688585b9234a0fdc8e9859f0f3e1b5c8eb918906ae1b0c556caa314ae47d45564aa385261d3447487e910b2229446283330c6a1c3c2a18aa307d626c28fbca3b14d647d614883e9238d47ce48188e8a3e31c7c39187270f0e1e0c1e286a91501475e488890d12322484498835505220fa4095833310b221843f487e511d222b43a687090a8544868eb9120a3df0b2c51551ed812a024c8f5c07901ad4486159912123d347a43df87bb15b147a65c087c915c1479e105821323aa271a8f2c6d708020c3a8f1c095012601e403d8ac10a0a159c2ad80d7158a2b2410582430252053407e8966a3c3193456a519f86aa467a8efc8db1081448650580950126141489051dd8a0a036a8edc417066e0c128ebca0b23ae093404a80930a02036a8ecc0fd2095475e505824d2261475604b80950b7e08028e9c09723a31db41bf51cf841a45aa8e6c3570e4e466c4ac8963129e0a441f48127238f0ccc42c91c38fd2468e474874ca33703ec825518d849a412a8c4c129024e26c28bfc09322fe0bd28c0c7270e9945fe0498021001e1aac14482ee94170acc0498021001e460450589eb126628841aa918d238e46248bb91a307ee4694527829122fe0bd417784110d560d64144517f96a61c848bb838107820f1c1d7917f12ee2a9407d83e921ca0c5a8c4ca21231a24cc4f58021003e003c3b0919b159a1f245a586ad0f121e0c8c591890e7a29f44bb811905122d0c07d826b1f65466e1e4878b0f0e1d048cd518da38a2d5c3d791a7239a2d2a505d18105661f1c3de87b1231a273c50591c3146e0f248cc49cf93fe273c4fb91cd8792472e356878a941746341fb82b30f7a460404b8355141628cc8d18947234a298c14890432396473440987e910b20ccc1f48ab9075e0dda8e6c097012605440a7820b043603cc0e1898aa3970254049807900f62c0c28180d8a08704a40938b3b13f6271a505d18d05661f1c8c08097012600840078761141628ac1e48fe10f1646ec3c381c915621acc3a0898305122d7c544838d04d6410a505d18d07ee1d843cf82b30e96282c2bf91198e7e286e37d8782941746341fb87610f3e460415980950126005c00789fb1436282c39f85550f06024437e80d894370fdc1ac91189417007c007811f14161bec3c54a0b812e46241d983c91436255c50789971416472608191af82ea3e7a8c6c2b30f961ec43e391810e96007c007917714262b644ee8ae50d5a0d543b087890f060f4c8c5873f023215fc8c689fb049d46061599181234e46bc8dfcae50f962d5a8d7c2b3230245dc3b0830b13d624cc56687c916960d548c28a7d0e821e1c3c1838107720f443548aa512ee2d0c1f082190e4646ba8d9c8ef11d946161cb917c86170acc8bb82d3012e1f1c3e58ad913ba0c2c537917d07020e2c20c8a9886170d543b084af094e1d043c186930d520c2c56887230e9a23ac3ef88bd0c1a17ac2f6871d15aa1b5c3cf879d2307100c2a485cca3030acc8c2918323660e048c091c5075a46fa8e3c129024e2cac4fd89b4a38b470c5ab87a716a5470e3de87b1172146fe8d191bf0f7a2ae48d282cb14c5469604a91a4a37f025455282cb234a293a8d1d1a316961ef45c051a38f761f1c5a95185856646cc1c082d30042003c1e583c507660a0c8d191bf230a45f453551bf801e007c08c91b9237e1ec449991bd14f946fe4a58a95237b03ec1338fb2a37325dc3d8898ea30b0fdc3b0879f22fa29f43e391851511468e15991b3076627ac3e387b114060fdc3b091a2a3670b4c04b80930042003c7f091b30f8e1ef43d891b9237a27fc4ed8a030f161d848dd86a90f0e072414389ef0e82254c4eb839104da410a8dec2d323661f1c3de87b123723f848de8ab9157a0fdc8e051bd85a646cc3e387bd0f6246e4010800f237a46fc1fb91c113160e442088359050645fc1339042a3831e2c3b091a0a37f0b4c010800f131e2e441c8878b0d520a1c5b58269208546f604b80930482071a8ddc01f001e1d843c3873f0e82047a8dcc4b1093e2e145c0878b0ec21aec8dbc73d0f0d46ce20a8241236546d65a587af16ad46ce7f08aa512ee0e448d9835908220fcc1658a4ea36725dc4f582d30042007c007828314fa04641338f42a3130f2c1e99188a36308544d351af881221d43f088ed0e9946b60a891ab944a23ca8d4c38b22f9469e3d887b31599469636f8308a347276c4fb8a030f3e1b7c8b3c2cb13a53f8604b91669e87025c0498fb11fc2065c7a151a18df61e7a8cfc2b7233b1d3442088db11e1466e0498021001e0bbc3598288a333024c5c29197146d46561ac8328a2eb46548ba51978d5a0bd28cac7c70f621f2c5728a1315b21d843568784a3271aa43c25191909e1f7c8c7c8eb0e9946361c08097012a29bc5098ae5124a259c39383bd01f6086c54c83171f2a213c0ba87df134e205420181ff024a05328c5c3c5079e462650987cb1441461e8be8a7ca30b1b7c1658a3aa30727ac3de89fea30345f48bfca7d0f7a2a428bec3550e4e099c8bdc74d062a45e68aa88eaa2ef45d45a987bf159945d63de87cb15c13e961338fa4840b0fd40ff420184020cf41025173812e024c0e189870206)) (q (ReplayFast.packedGroup 6 0x3e5410483f503fe104c09283810792273c0a889b91f6306740c88f38937326e44af4f9586ae12bc2538f95131e257c3d78101130625bc2a985d51f5b14142f44f9581f6267c093820d02a13d9e10582450472054c0a880f3024e29044a780fb133d266e159835710361f94479899b15531c943a6499b90862aa44cd8f35003e003c08d896f1482466c53b4a41878a0d644fbc7410651266e55489ad10361f9447982b306ae210c1ea8a0b0e961cfc2b3899b0de21ebc3a687270cf62a541e28359064e18843c5499b9e6a0d5c4fb898f170a266c8b0919b152927de79a855313ee290279ac0970126450a4fbd16110361f94479835713ee46044af4a4190361f9447988130fd222941ab8097012a2ccc3a681290e12150c2cf85ad040226fa4fbc55310361f9447988130fd222941ab8097012a007c00791610232466c53d81290e9a1c2452085430b3e08024d6c84307aa0acc04b8093003e003c50189e30f5e27dc4e79161038e26b2554ca0b049a210a551cb070f5e2bea520c55322c246244cf8a7b0b5a150a421c3d514160acc421820b15461f243d98351170a280c4a58aa9164e159c2a98b07167e01ec0948a4102a12aa61a8820b0e4a2aa476e815302a203f4093898f045a272a554c5e7012a024c03c80d895472a8c505884304160f541598ae5124a27743d7835715b22aa45628f671e6a01ec8f18ac1102608dc2ad87e9134e2b248c488a50b5a435279ac72506ae3cd27b3c097012603f44c981c912cd3cd60a98edd90361f94479874c932703f4080899295531ebc56c83570ace154c5608ac900f604a476e81509547282c42183d5056603cc5548ae5124a27743d7835715b22a8c2b3855315822b2403d8129029e3b76409881b0fd21f9445288f30e9a1c24391854515a2110c8f04aa3803e003c5514aa994160f54159801f001e1f243d98351170a280c4a5899b1547090c08d499b81e6159c2a98aa290870f5450582b3108603cc4f985670aa6266c3e487b306a22e14501894b15472c1c59f807b0252053c520c81310361fa43f288a511e61d3438487230a8a2dac221864d16f1266e5728925133627724f9c0970126007c007811b023e0f440e3499b86ae025c04a85670aa62b04564807b0252053c409881b0fd21f9445288f30e9a1c242a1859f0b5a08044d34843812e02540498017001e070c3c48967124a412c4e980fd134e2b1410085670bc244d23c4c093012e070c3d9894b131e08648b543d58566282c89083d5012e024c421859f0bc2178c2dc85bf13361e2448889dd07ee273c8dd8413038e0d644a9919b13ad273e488801f001e0f2c1e289ad92a6275c08c919a8f130acc505912107aa210c2f085e30b7e167c2dc899b135a1e2449289d3139e46ea4e9c0970126070c8e78966939f249404b8093139e29bc1e883b9079e0c844b38a99142608340ba8f3505ae3f6a4e7c381003e003c188917d02320f4c50949ad8ec2007c00789f32312274c4d6873f22ca1e1c4cf838107960f2408c89ce93e71d841fb8097012627cc8dd8413038e1e1c1ac89070e7e24748258103125927ce1c083c5079224744f7d17d1229274e04a8093002e003c09389ad0ace44d24e7d19b137345f44ab49ad8ec20fdc3cf86c323a60d5400f800f13720f2c1e2811b134626b4393919b0dc62a8c4bf49b987ee1d8404b80932376104c0e3878706b21c7c3a688e90fd222944d1919b12de43544b949ad8126025c0e183c5239a268e53b91d912bd266e04a8093002e003c20287c906a21e2449f8b3323da049c109815101ae204c04887e90ace229486a8b1a90871d8488587a107be0ff420184010f12266c42189250f9224fa4cdc9dd0f9227da421c12706ae210c39e87830d66266c3e48ab123de296a4cdca9914820b2c509499392ce0f44537484393261f24520884315a1264e52d8b5f10870a4439191c68f13269c3e489be87ab1d84010801f001e266c10585e322161e843ce83df07fa100c20086c30dae44644218a1b0f121d0439e8993134e268c4d6899f023e26e414483830202461413589971f620f4c35683d4908724444928919125a24ec1aa82910e4a1d3447488ed0fd21f844628875217e102449b83810d521e2a3c4d1190d86082c00f800f06ae049c50d87410e7a047c3c489d313c627cc4f789d702020a5c2f6814d223618d23c4c0210e82003c39e82890e3e0d5c8fb88430f12090c1eac09305e60f52421c73d0e821c7c04b80930d5a1e0442181c91ece03ec7d9499b8ec2025c00b800f23aa273c4cd871f0e461c9439387870f061aa456889ef137224dc5898a810426159c1e883b901222bcc4bd8aa900f605d476e4f6786aa256414891c693b7025c04a8f671f5a075c7ca499b939e47543b0874b13b60f7c2008aad0f3a167c2dc899b122227744e9899306ae462410991c3105221640ef82fb0665266e3b0874b13b62ab43ce85b908020f7c4e791d506aa1d3447487e910b2266c486891912620a44095833293371d843ce85b923aa46244cd4aad867a1d8425380170f361b5c2f484ff0dfa114c3c187170e7e15442c0499b86aa10041ef91d50ec20254049879d0bc21d3447488f30fd21f9442c881b06660a44520899b0426459a4edc9cf23aa1d848e9879f0f421b0c36b86df0b3e17842dc91d706ae462455680950126) (ReplayFast.packedGroup 6 0x2af454a898f167e2c1c4a58b79071a03ec2218fbe94071ed449f8b331512260c55880fb0b460e347e149eb86c212bc2538097169e2ad45468987171a0e3420883f5138617444f1c5a702ea3fd24eec61f0875266e00f800f13b90c2e39f801f001e266c18589dd8232058420a430b8e7e1e1c3c58761041346e41048a7d0f622a52104c09708320084007830b0f8e1ec45c28abd0d521ab41c69199051608245b5430b812e1064010800f154a2d5c1c687af0615273e37486510d75266e8b689e68fc729f43e58a6e86172d2c35486ad05162d0c510820984da3d0a06bc097056608244a987e10fc61f2c06b89e713ba1d841858419153245bc537899b12ce273c1c6873f22fa45d24e7cac514de007c007896702420e340818fc08617254c159820901ae279c3f187cb13ba1f1c56c89cf14de0c2c8c549cf87020d54049872722fa1d3450988eb0d5a1f7c4278315135b098417940d785661f8c3f0895301ae0f544e787b11406105454a8381079226b2420c72521aa1d348f988a48fc71f844a9820901ae0acc4f587e310822d5c3d78b4b13c6254c3f089cf0fc5278e4f58a7d13c63f848bf8aa5235228824f1c381079245f4510484186c60fdc209838107920f148c38a208fc70acc10489eb06aa254c06b809313ce2b343b087c91696293c53b874d11e21f8c42082b104c2278c53e918514421ab417949e384c21d041ae8327231609a44f14a778e3e1c8c4f1cb430d521e0a3f0c9530412035c159816b02c2278c4f38a7713d62b341aa87c91696293c3f0871f0e4a1c9c5878a7d045e156419589b5165609841f2812b16070ac4476c33321c620f23f0c3550416025c3a688ed0fc208ec117887512ee26d41f2840907020e1c20c8aa494f71d041954a4f812a0a3c1498291168e47945274a7785661f2c4f1820912a6279c3e38ad90ec2024c010800f0616284c35682f505e61e0c8c58625051128ee0ee8333220e20b24f3d1a7237d278e12380d6933f2a540818b2692a7082406b82b322ee091c06b82b3041245dc1ea91c4908725dc3de898a85730ae4825420981ae0acc04b8093041208fc42181c290af0ff48e94843812e08fc04a88570402157c2ba856b01e6043c42187250e4e29da421c84312a6278c4bf89e692a7210c2538017004611444a9899f14ee29cc53d812b0a161d3447488eb0fd21f7c452889f21aa151429685ad08ba110c2168a95150a2a042f790c91476275e148919e9337025c04981c692a7025c049874d11d61f7c42783170702071a42bc23f012e024c0e1816522911f9e3f3885690870d541a589d684130acc06b856b133625bc392855f12e6142c104895306aa210a4cdc0d70492266a548c4430a89294e3b0879c94172c9c3d98ac493b7025c04989db14163ccc0c98fa09417025c04a81d503a23d924ffc121139f0f1420a499b8412035c8258165012a024c06a497f8a16210e3a6852b11d6206647e889e8413035c104881912a5082606b855f0aea15ac1598355041220644b7896b12e61c943a688e90fd22294124850b1086110c4bf899b129e04ac86a859f0b5a263c3b0879d22161b5c4b387c91305266e04b8095040204bc2df81ff131e0fd43d989669087025c04a85450a8204ac2cf8201129d206612482b88413035c159824904121efc3d382b9131e259c1eac36322d10ae6079916b012e024c7d84209812e024c4c58fb101e645aa06bc2b3002e003c50583d501ae08241ab884313361ecc3d38ae113fe294c4c58b230ace154c0488b03167601ec0948edb01f6273c548815106b21d1c40c832b0fc6098442082b89647294c4c58b2301fa4632529c09701262e024cdc20906ae025c0498017001e280c5c887bf0e422b944cd85670aa62dd40488b07167e01ec094874d11e61f9440d81510416273c0e1898e939f025c0498a5293372c9c4e7810101fa2a544cd898e939f025c04989cf170309140e149cf812e02544c7904b1f3e3dac2f182391fa6075c4e5499b812e024c12283c30381210e15983d501ae0824505801f001e03cc4218a0317221efc3908ae5139e266c5bac3570ace154c5838b3f00f604a43a689efa356053a4e7c0970126007c0078119152a09140e38381078e26b68be8a3690870acc1ea80d70412282c04b8093003e003c3d787b30f4e2e0457089ff10862a4408c8245038e0e041e3917d1465210e00f800f1086266e08d8911848a0f0c20a484393fe03cc1ab85670aa62c0c59d807b0252053c409881b0fd21f9445288f30e9a1c24391854516ce110c3268b748413251c3d3894a81af0f5450582b3003e003c42189b901ae252c3d7893f041204648b0811a84132904126891d122210541c083c913dd035e5058843049a0acc50583d5108626e410480d7133629044d6919b1345035e03c80950126263c3d789830a0a035a4d6c843133629041048a0b137214842b389ad00f629cc8cd896a9337282c42189b9003e003c4cd81189373091479a499b9086282c126820910860f5450582b3003e003c79a811b0a42159c8b089ad00f62a8a104c2b306ae210c505801f001e266c7b38f35041203cc08c811b029e0f141ac855308260fd48c442099416210c159835713363d9c79a8097012a2904104814f024a049c8258205129d0826505884305660d5c4cd8f671e6a0f5404b80950126))) (q (q (ReplayFast.packedGroup 6 0x28be3b084b1094e2e02515c4b1095e129c0118021003e005c3c2865915fe28ac884864114a528ae42b8ab516c6127c007802308761d8451587170e3e1cfc3a08b1f151a10b41c18a2f0b721e8419e8550945f2c7c59b85810a1628bc42a87e51142149a53ec1c3130d28be1a280970126430418b8a2f0206261c11f83d3038d28ae5b187610962127c515856b0aa6250c3c38783166e0d3c09483810d760f3c1e98a8d130e1cc410c8a5f81f6293e8ae831694572d8c3b084af0046007c58f842d1442280c28f855f163e12c424f801f001e1e1c3c186bb079e0f4c08f8a8d1f6a040c4c34a218962127c00f800f0bc61e1c3c186bb079e0f4c09082b9130d280e3b08a530c761c723c2c7610ce21cd42b4855d0a3e280a187c7b70f92070406b84b1094e127c0118017001e2e3433786590aee15a42ae866508762c1c22986e516f2252c5938b3f16d617b4397850b088604a421685452132229437987e91176182a0e0c7850382293c25380d70f0a070452f87350cb2008c25880210cca17e404a830f0dd210043f141c18f0a035c0e0866514562df45108b3a9457035c0e086650f0a288459d8b22944312c4253809507ee3b243f18ef2838307041e283cb07920ecc3c28021001e0a2c7a18a2115122ac45af8a2b04da260c5448097012a024c00f800f223a036c08c893f046a03ec4df81751f2d28863c281c11e86127c25883c90d76003c1e2802105160f2c1d98381012e2d1c5108a7d169e2ad44c38a8d16c609b434b8fe520a205d42ef89c3046a404253ec7c714fa2d0c4f3c72713cd3d0e253849f1e6b121c2834a21945e1f1c5104b4781ae07043c2849f09620f2435d800f078a008414584a7012a024c33786590a0e449420580d9057e0c143748ec9225228843da8a3696472e343da8b4e94770fac0ba8a3a94ef1c9c53b4a3b86ae049c51d4b0f8a9a1732552c169049d2a661fa84168fc70a6c182478581ae19ac0e084a7003e005c00786570cda114c3c287170e7e1d042c2857b218a1f8c1e58121153212bc25385d1161e08c415c4a9986ce0fdc54c49e784da29da3f1c7850e7e035c335866d0b0a1f8c37f911c8fc7035c336866b0f0a1cfc4cd858506ce1d040e0871f0e26198404b80930042003c3cf833b0fc62d1c1e981c30516059416447e3933619b42bd89fb0b0a0e040b0899b16460ff44f3833b06ce025c164823b04c21f8c5468b1f138647244c347e38fc629de1a5917a8f0b008c258802101ae198432b85f90cd61e141b08a769533091c20b4785802e129c06b866d0cae114c330866b038212bc010800f15321e144cd83c907960a2c5878aa505920cec19f8417048e08d42c285830ba214542a84f33803e003c57dc16102312a961e5849f0cc2003c011866d0876005c253865708a619ac257801f154a105c19e83f50ba22bec15c853302412c3e8dc898695f715442c1857b02ca14f2552c3cb003e003c0b481190b0a160c28a853c8f0b008c258802101ae198432b85f90f090c3e3b0830f0e392a6601184b10042035c33086570bf219ac0e083c514ef266c3c2c7610e3a286c187c761095e129c52991830f3d0c2e20086df05360c3a0e0c0d7061619ac0e0874122da1e124f3cab515321f2c55247858616070406b835b0e820c9c13d8329012e10644cd8415082205841fa83f30f0a045c4f349e38e361e1a3c2c4a7095e17448a289e30f0a1ec48a049e3956a1ec45524785812e28bc5a789c3130e0e444f1430b81ae07041ad8741064e09f413d84b1093e1aec3c541c1812e106406b84a7093e008c007830b03821cd4337866b0cca10e42838a770f0a2a245588b1b15f62d7c2168b0f14560e2c136903e8f0b129c24f8507161e1e125c0c7a114a62dd620086e8961f024c5874785801e127c0118439012e106425880210d760a2c3c28b810ec21ed451b8b6b160e2af454a8b2707161a5c216908a8383035c0e08a5f06c23ccc5ba8b4f0f6a284c5c64b7581ae070452f836116e93cce06b81c114be0d845be8b7594262cea52fca5f16962df43e58ad894bf297c5ba87c715993bce32886e89703127c25886bb154a29f45a58b43144209b41c58697208d2dd63e487cb1695082639e91928383035c185820913d60704010800f16ea0cec5c083350592198414541c1964607045a34b818126465a5a3c01f001e04845a34b75a38208225a3c2b912ee259c3e589868383025c049801f001e2c8c0e08165023d2c8e0b4808f0b0927ae1b08a1284130c2c06b899b082a082411e89e78cda1612104c99b012e106400f800f024227ac104878a9337279c882430b812e024c39f830b0f0e1e2c0e387611646266c12089e6967746d43e387b117092c8e06b84b1094e127c049856d0cd6199428386bb161f29dc1774a4f95de2b345278b5695df451c7798b8494ef025404982c501b1266e04b8419095e129c010800f169e2ad45468b8d220a1ed41158b7d1386174435486ad0b4e2d8c517828b04da0e2c822430b8e7e025c20c830b22da266a509c3f70821280e32c86650bf21c724cdc0d7095e129c00f800f133644142b685710aae04642e5866b0cb2284c5018acd149f1edc5a5499b81ae12bc2538023002e266c4f5856d0ae2155c22885cb0cd619645098a03154a29f44bb893315de0e3407d8fbe9427129c00b802308a2) (ReplayFast.packedGroup 6 0x54440987e9114a231432b8b71088617b431985470d861e3c5298b8c8833082c1ab81511026206c3f487e5114a23cc32b874d0e121c8c5ad8a91165d0c3e0e081c91f5a07042f091248393070406b84b1093e025c049830f087e2b640e485690e7e15ac2a98b7d127e2ccc1ab87b302522e143b090df0f0e1e0c4df8381042610641e883d315121aec39387850bc6070c0798a4e8f0b194451744198ad624fc86f89bf10ae2ac439f87610f0e1e0c258849f130605d420c82b90bc61e844e7833501f62a2453d83cf12fd106639f87610f061e1c2b584b1093e007c0078533168604620e4c30f1636035c0e0843f15b2025c04984190f0a070c0e4820b045a08fc1c083d1137e24fc544834f024e1ccc0808a4e8f0b106418780d7038210fc56c84b1093e007c0078785047e06ec08f878b06b61d04193827b12ff09f435d478581e62c6c04b8093038e27cc1e885770abe2a245be8b33068a1ccc4bf4419861e035c0e0843f15b212c4257849f0046007c007898308320ae408d81210aee157c3a08b7d0a3e1ecc5c28761168d106618789831636035c0e0843f15b2025c105878512de274c55884190ece0ee41c0837f15120f7c1a28733062e276e42787df10e610224e9c1c1061e2c6c3c289cf02ea08dc4df49cf812e3e7a4cfc81b06de1f94435496f803e003c0b0811a8f0b03f4124893e887f025c00f800f1372260c21f8b1b12de10645588785049608e449f811b137e03f4520817515120e347cc47858f1612c424f801f001e0ae409087410f0925be4dc8983003e003c1e2812112f510fe4dc8983003e003c2b589cf0ace008c2b5873f137212c424f801f001e1e1c3c5871b0f0a04644ee853c861f070406b84b1094e127c04a801f001e0c3c4dc843f0ad21cfc2b58567133e25bc3c3878b0e361e1408c89d307e61f8a3c2c3610f0a0c9c13d86ba93a7025c20c89b90e7e127c011800f148214f4503843b0f5e1acc8a2496f937225bc00f800f139f0f1412681190571267e3b083f70f0e1e0c3f18ec90792273a21fc0d7061e0d840e0843f0ec20fdc88585e3082d10fe0e0830f1372035c00f800f087e19943c28121137225bc4bdc24d057125be4c387af131d24c62ea85e8923b0cf40b747858e7a0d841e2827d064d10fe06b830f038226e424f8023003e003c21f87850f5e263c5938b6b123a15d41258aa3085a27fc04b80931482267c7d48f2f03263e6a48ecb270e4a263c04b801f001e046c4a58a4106ae03f454a874d11d61f7c427831707020e3420c8abc8f0b26e425884af094e025400f800f126207344b786e514060c2408d8a4113a619bc2ae85d512f624745898b2715d21e14585497b894e12c437289b912f625ac4c7878512e5247604b891d13b6179c5248a211f3a1bdc7d14a2183ae2882524cfd90dee3f4248ec0fd02062472510c0951ed5274e00f800f0236025c04a8b8d163e261c4a18a2114ae03f47d18f6d03ae3f624b7c023093e003c21f89b9012e025400f86590cb62c7c5b1898715fe10b44b7811b1286288407e8fc71f36075c7b4496f971a073425784a7012e024c2af824b166e17542d68ffb1eb2064c8114931812e02544988659138608e41fa820103fe04bc51049318046127c007843f137212c42538095003e1b941848a03023629044988a6712962a545938b6b16f21b1c080896f13a524c64dc801f001e280c08d8a41094e005c52b89d308b2114c338855d12621e145408b5b162624dc0808a489263007c007811b0046127c21f893112e62c2c77a80fd1f91295e36486c514ad280e2bb85750ce1274e4dc8097012a007c007811b1482274c2b989c3144208e410049d3803e003c08d8097012629cc574896b135624a408082391d991e162538023002e14fc22b849f001e10fc4dc801f08b219c42bb811b1482274c22186c50f09274e52b8a85162e24ec364810112df10b47e44785812e024c7ae909920063f34216819712dd0c3e18781c101ae12c4253849f0046005c0078785134e437c57287af15ba19bc32c85690aba1994560845108722b543728ac515922b4422186c5085a42623c2c30f0382035c25884af094e127c0118021003e005c00781cd13a62b7433786590ad215743328ac108a210e456a8ac515921e14568844315ca175421685ad212d274e18781c101ae12c424f87af15ca1d84501873f0ad61e1c3c1892507020d5c4e985e3145e194456886bb0e460f3c1e9874d14de259c47580fb0fbe213c18b49d38ad6249439f87830f0e12c424f801f001e274c2998b2314fa1aec1e7811894071d8425884af093e008c00f8ac516762b2428f812b1406167c420834b14de1d045a3c7870f062d0e1e786bb1647184c38e4a03958a2cec564850b0046007c257851f0e4a28bc50186510cb61d045688ac114de10b41a5874d164623aa59dc7250ec2156c2af85b9158224943d08a53145e0d5c19e86410ca21d342a88ad111d614242168b238fbe227c2934a8d8256142c2a249a3a2f20c5a187c1c101ae1f244d1830e9443025c04985e313e6288253ec4b1093e025c04981c70f0628ae1e986ba93471d8425780970126008c00f89a30e7a19943288a2f0bc616e43c186130e3a147c2998a21857229f24d1c761012e024c51585730ace15d432d8b1f128628bc2f18a2113e6070c3a091731345)) (q (ReplayFast.packedGroup 6 0x724159895303820254049820b01b6072425884a7076e258c4bd91690dd5070604a820b039207041848a63082a24ec4c583c7076228cc1658ab8918b45a41b1836101210ace0e0820b012e02541008918839307040e482b3024a2b845a987b91721206e40082b991f2233a159c20b12ae0acc0e0893704160c3c4e342b3839212bc25385d1125226d44d387b913950726496881b041607248ea899e83930acc15c81c1039223148f389468393206c0e081c915c10ace1058093012a0acc06d49199252271a159c20b056647540e088c51326271a462c1c91037082c049800f002e025440d88c5057227ec06d80d50a06270c04848c584160eda40dc20b05660ede049809523b90ace0e083b70566049457042b38416024c04a87cb01aa022c15943b7838204945a941c184161dd449f892d076e206c4628919159a070440d893f12322b343d68b56918b127c25388c50a0d24661db8363041626e240dc3b70416206c1b189b89037082c1db87c50f56206c49f8775095e129c4d38919227224a240dc097012a04bc40d81ff08062b92492c1c3129d23160498095011a03521dbc92d127e082c4cf86f1137e0edc462441992ee1eac4c742b988322b3415c89328833273c20c8924939f08748d843b7927e082c496899f137e140c00780170126025406a8091138627ec3ba81c1076e46c456649c38cd6160a4a9c20522d20d844a94205895e025c25380950ba208142e549bf841624fc496899f0126003c00b809501aa140c0488361137345a44dc42058a9e08124dcc93f041612bc253881b0ba224a44d5c9b50f56272a4cfc49f0126129c04a8507091203524cdc4af094e440c1fb85ca93271784494493f926e24fa4bfc55f0ba925ee1b0836304162566049800f002e025406a8501012124fe4ac893f0416269c4968505137e1ea43dd89cb138625be1fb896786ca105a4b1c09507e6476a49dc097012624ec7f6495f82ea0dba4acc20b12af025c04a82010126178406d494b812e02544a1c339066a07fa40dc097012a206a49fc20b012602543e187ad127e47548ee8b84927f1f0c49b892d0a0a26fa49dc1931e9924064818900926f24a42f0892d84164492494c097012a24a47f781cf1f0524a604b809503a207547b74919a2ee2b7248ac58b03ae05fa486c33d082d241e1228414918b266c06b866b15de2d2a44fc241082921ee071817e90cb1f7c04e48599002214647c887a909f1bfc283481b87ea105c19c81fe8fd3207c3f947e5813610bc3efc7fd10de22023c4c3c502311e1644388e71005184645988f71125182e2668061013e10fe86e80b08383035c33581c0861723bc42841db82020c5a0e0c857012a0c2c0ed809303822ad45c483890eb610fc3e28b4f0a0a245406d80d9128608dc1218079069e270c4c3812702ea267c0a845099206219221fc093012a082c06d80d50a0a022c5a7821d1285070604a84050126070406d850522ed106610b890c8573084c10e89b483b70f841f18a3e8383082c1a880950616101442b80930f7e45dc55c8a630bce245411b824307c203644a389c7131601e4821817502a2204c481885910520ccc17d81da824b035c04a8093038207243358125061e082c2f185e7049a092406c8079011e2bfc15c8ac1125219843d98351024e2bcc58381510616294c36b8813148a1b0c57b87e9052e231485f42b995822bfc4d587b321be2c1a092c419001e035c0e4866b0382007c3308125163e2d8c216843f0a12261c15c89150235142604b8093038624544f9443f801e127c01184590872090c58f898712de3f1412480fd128504960e48419001e070400f812506ae0d441a5843f0a1226e420a83c502420ae44af443f887e142648a8924887f092c48341258832070406b801f001e24642af812513720d8408d824d082e105415c83f307e20f244524125838224642af841901ae07243358097012604944f982b90386259c3c487610b721e845568a52824b1e1448c841908b207240e080d7094e005c10585e3087e2b1449b87250cc22b44216874d11d623cc3ef87e5113e22f440d865715aa17b430586930f16264c0a6852d024a14242a8443f8382179c2f189190832072406b87b3125a282c21f88eb0fbe213c44f88bd0c2224ec3308b6a92771c9425884a7012a10b432b8b790bda182c34987030fc61bba308c7b308b2129c00b8611126f195c2294611867a0cd439285510a121c5c38d87830cc21a4c3568b6b146e10b4860852d0c22458c54a492d8bc6116425380170ec21e84529833d0dae114c2a8871714351e160e089190abe106422c80d70392129c00b892d0e4a241c49287b312961d842dc87a114a60cf436b8453127615443c2871711d61e0c33087df0d2624dc45e842d0bda182a483c01f001e26e408d897b120d246622c841901ae072433581c10b022456282911c914b25644b182cb12ad1e1621f87610e9a1c7c39187250f061aa4589443f95522c9a20cc0d7039219ac0e080950e7e15ac187824d083224944a187b312961d8418588570f06246449086ad0596245220cc1c1061e025406b81c90cd61cfc2b3824d08322b0457f87b3160e1d8418588570f06291454e86ad0596285a20cc30f0382035c0e4866b0aa6082c2f38661046e462404a809301b201e412685e308322cdc56e8b63069e) (q (ReplayFast.packedGroup 6 0x235a6c6c46b087532ee1fe876d0f492c8e30e8b22972310043cf4b8d88ea21da5c4c60d117e2182556c4d315592e1624b8b81894a1aea5bec8c910b92de634486fb0d752dc6346868b16d714c429b871c8ffb22043fe809a96b709a42184b538c420a1a59bc0470a722cda5a7c73f0f0d2d2e44187ea968f436c0584b43816e435c167444f8c82113a59dc4e321e12cde24184389667153422747dd8d02094c3ee87e0892b1a0424a4ae595ca10c2597c45d085d2af612d8abc964f22f44634b1f835a2c3a58dc2ff059d2c5e37785cf0c622c4e29f844a8c5b0964015461b8c3618b438e4b0f81d2061a585c02d01352c1e32086e89607015c0584aff85be261a564c4df08a12af630b863b0bf12ab602b82ff0165099613287d0953b015c0594a3b89c201c405f493b858a024249bc5d1120b1db41fe83789207075c48a8005016123f6012811891f7190422948f980e221ba47bc0570fe6436c05948ef8166001c16748e7805a2af23ebc0390fad23962608aac91c7130454e48e1841a28ea46fc41b1591236e02189369173065c762487789ba4422217c41b085d10ce20d84328863106c218444b883a112a222c41d0889112620e8448888f1074223486f89be24ea422c8771089207643b881c90b723bc42d47dd90de1f72404c86f1011125647c84948fa723e43e9459191721642456c8b91159228645c88a0904f22e441348bf91b622fa444c8db111122f647e88de916f23f447d48b391fa22f2433c8fd10cd209647e88249053240c41448b1916e2412436c8b710d91f5647387d4910f239c443485f91ee217a3e8c8f70fa1223e47b88b28e232394388488d91c61c42430c8e10e2116464588590892b223c24a485f911a1252199c8610665217642f833290b7217419947d990b60cca005c7d900151f4e3e9800a8fbb1f7400547d58faa002a3e8c7d100152bde26690e095e7011c21d48918846224248cc0931231174e21185d28313025c0c44185812e06120c5c0970315063604b818c88af109422b444f884a113a577c095219902fe04a80be830f025c0c3451f884e147a054c093015110e6211843895d31cc48604455884a1152228c42508a117e621485f8886f108c21b443d884610f221dc4230875235e21190ca916b235c45a4ae590a21fb2570c4df09652b7626e8b0e91b322dc46c46238c2a188c38e49298d020b7c4944ad98f1e1b4256ac04f050d2b36030841d0fda2004442807f010202c4059844702520fbc1488abc959300e417186070fad2b060338ac0958b0b7c04e4ac180d20d0255ec97b00fe2ae61a98b029563445415848d191a21a72551c45b00722a8c2794aad805a2ab23f8c86f0fe12ab654e8aa3912a1fd404d4a9d88be13ca54ac05d12f52a46243858295130ccc38890e910b50a361618340850b0a340098284950b0d641b181189503145c2ce41f183e20d0253ec2c70681218e199887710c5208647c8820941f283c8144a7b8cf619e42f7864a94e70114162828c94df108c25a843894cf407c0c98ff294c71fb43fac8f90fe9296e2f0850694af108c029843a931f025c4c74a49959e2b9c3d88ade948b1dac3d04a3f9b1a36043d88d90832b28fc0d081951e7128fe79f819b1fbd28de188811e94670cdc1834a2f8cbe0a22510c5150e39237e46f87109317262c65d4a1b809206cc0748120942f04bc1ff81fe941f06548024a0b80360a1a417c8b9105d233e00e84b2901b233c47c8894810b23e44064083810a0004041480f91ce203a454c8ef1151281e14d8306906f21bc41b4a03896627fe348868f0e39267e04a899e93f7108c0238483087527ce01384b293bb04fc08d49d392a208d44b449cf8ece0de24e3c4290e3926fe1b1840e93730d8420849ab891e21ea3fec86f0ff9269e0cd809e906b235c41a499f817e265e03280de9327108c25e804d0c4e10ea4c7c0e90b2e061a4c5c0a51b4d261e016809c9307065c43d497b805a02024b1c2df013d256608d83c3023d255e023809092a701ac2368452928f0c14377493f813a20e434f493b8c8211ac22947e580721f9249bc2c702c60242499c035033a026a0f4c1e903da0d02496c293217d24a601a80a110721a72469c8b711a5246625e80a88ba7014c21e45cf8ba6128c2e748c58dba1b5425943b587fa454a13bc3b506520c9c1bb804f04ee03a40154891808e120c21e485786ba0ca2421d1e915ba2e243e18b7c8fff01fc3f7c7ff11ee1faa3f0c8910929129e4288894883300e404e820589e207063fe886f1135003e049800f038208147a6819b20b9081604b8fec8383003c0e08241049a262c1028419061f0d94509400f83820934120800f12ee262c42189870f82260c33587e0801f0c3c0e08241046a091c04b8093001e007c7a68fed032e3ee408c8321078240dc16b8a0f02ea265a187c1c1049a12bc1208235048e003c253801f10ae0eb42e88119012e024c04a8f811e9a3fb483d8fb903ae065c4a742b391ce1fba102c843130d07061028093012a036c0e083f7082e0d8c1b08958838308141db809503823dcc25884a712c61bac80e82ff14ce298c3d48a5a840b070404a8f73012e3f741598205040240640eb89ab138d0ace049809501b6267c049809501aa036c00780170a0623120e0c20b061e07020e4c0950126267c06d41c18416) (ReplayFast.packedGroup 6 0x14fc8fc425584aa42fa92ac05d0891494e3b491cca4a3188435c40ef81de147a43bc42508d221da927c7e901354936038924b884a21da924c46b14ad1c26235862a8a5f0d3411245298a5e1c2429451c1869247027eec12b21a9054e395852e8297054c197814a80e701cc7ee5247897a10e2922c08b06ce05ba921c4d509ae1542920c8f50e9948fe2308057098e1fcc3fb90db056602cc0588081243a049c1f7829106a6453291ec19b120546168c2807ea477017422e807ea473016c8a85237a33a0ac291ac0a505e948c618c9155246148ce285852aa46323ac8c0522fa31a0c62102c20501352b862128ae08fdf015c2638b030fde4872544c5ed151148b60c989aaa45701c42708450889f137c22749f393e6062a914c46109e124761b1891d0825489e027811f244b00941445223899a25ea910c4c709e1487e0eb8b029b331cfc3c14d978b7e365620187a298cb0d5c093885a87470e741d183911bf5318e632838718c60e0c633438798ca0e1c1c68d949b27015c5a3808098cb31946c983991b310e6e1cd8da71b2e0e0c6cf439b873636641c78d9487370e241cd8d92a0bf0e3453b4ae580662b9490e4131822a417a096c131025a00aa90ec461006601fa90dc0390139486626380b28fff131c02b87ff0165240e40f90db09a2240a3efc0390fbd485e09a802aa0bf1d1c195502f85ca0b8c81742e1a0be0b8481d40af80ae02ba90ac4c70169484e021804901b102de03084cd016d484666e8c95071e328a907c4a709e5483601e842ea41731c4637869518e948263f388fea40f00e4432842ea40b1304279520380ae0202900c04f0231436607381188faf106c3eb4915a1b224528ffcac1012147f633f84c510bd10fe02b843ea3f7073429f85b4a3f307342e651f780c21122881c191220547d63c785b292f7018422341c1838213d2473c02d00ae2a74058897b00fe0fbc093829111cd0b4634082d0a3e7017422351f1894e10ba4d5c0390135202e0a1819101c6041c40590db103e26aa8f7c4770122159422851ed8632455c0a746c185260ad235cc6b9093a1b028f4c07b233d479e2dc910aa3cb04a41a4814d1026205476591550a861c2418b51e38b2e062214fc02b053e0d028f0c127042a054287bc2a521ed1d8e3b187650965476e22d84f0a3b31d7c1b751d7848a0f0c20951d388021b7c76451cf8dae1e8a8e6c8c50f3d471625a8af2a387049c8e0c101029946fe26384f3101202ca8ddc6890d7946e63b087a0a36b1c048d8c4b70a0d1f860eb858b0fc202c28d4c03705c602728d3d16d11c5466e28f8f98859f147c7cd425584aa0a5c167425784a6095c12a88b2a2f745ec14351998d121ada8cbcb271259464e18a82b1231b477c4295107a20e2c3a459c2b1116618328c5c4ad0d7522ce459883e9f8f00bc7e351898b2e461e0d98b0ea30b45cc278416b82d6056c1a04b47968e1faa8c1c1ad03ce2c3a8bdc2510fa53e6636086bb0ec63e628bbc7d50fed45d65a388929013202444d51738fe2226a797c05d005a3cba8b6c887112d45ae27285cca2cf070404e516589a2075405a4a03884a280a8b1c019012145862cb8206a2a714cc38e51498d121baa3f0c8090fc1216601984cd08ba2c0c42c8430931f07dc4c7427f8e8a09fa1bdc76706f5451e3f88080a28b17bc38e5143809212f482151418b2a12ca89cc03f0c0e10ca89ac061099a02c24eec033085e01fc29089dc84ff09fc1934ecd890a3b32821c4812085280e26f8a02a2571a04167512980d6109423b8876a1c701ac871512585fe2bda890c33f060d447612987d2a23711d447d511980e22e362128b8ca22b038c84551098eda0ff43cf510787f6062a5a1c2ff1685441658d90d715ed26ae02b89aaa20700bc02b8fc70fda1fac41090db135543c60e78b0280fb01f418882ab050543a615085f704bd438e23c88fa94fb0afc53e415d82da05741a050e1885a2b4a0fdc1fb03fa0d02866c0e90315432e27284b2a18312cc0c5876f06f1185621c843b0c2a2daa84cc2790055174e31385d2a11707442c5817e9e5f06747978fc6a0a30c0c4cf458f8d0e0b3a036c06d00de0d020f8c1f503e116362c6858f0a56412e450888ca08f142c2a1852b1032229a822c73b0ea60c9a821c539087140fe00d8288a023454441e82b682b3059c0ac8340a00b435c05a4265884a09927fac2211fcb20d44024fe1808644aa7eec07506813f6e2688fda9357073c4d580b09fb707540584fd98a92147a7e8c061099a073c0c98fcd8162437404d4b3b8d12025c59d4fc980ae01fa3efc7df01352b1601c8ac49f8f050c03f48fb89be23ea7e1c61f11ad3efe32086749f6312fc175804b015109963448ae0821309940844ecd89763b327d4c1190e8e046a7d0c3f308211f7e3ef84309f3b20043fa809c9f371a347ccc68b0e393e5608c811b0e8e0c9a7b9c4491edf0be431886e896371a1c1298b1a9edb17ec2184f6b85560202315c4bb0c552c1e34484df0df62c1a77ac4d11de93da612d863d0bf13d9e075851e95ab0094143462b8c56295a3c2cad50651048e224878515ed0476091801102393d960f180be9ebb166438e4b1f83c62c7a7acc3f9139d3cbe531809a9deb075c0584ef385ae261c3f990db155923be3fd87f30fb6436c4774ecd8c3e2bca762c61f0902))))) (q (q (q (ReplayFast.packedGroup 6 0x18e773867f0c62112422286cd00c647f43ae85a921d54b6e45690d49dcf1c0c33a4645863e48020abc48d25b5039e0ab80e7027905b60608f5102da267c7a090ff21c644a4773416d81824cc47a890e31ea6267c20d867f098a3cec37a932911264c5479b85db008a13840328479058a114422980910c6219140b6855f24da07c469585ab23f94cc68948f4ea653130c2ed84ee87f30fe4183528d808a0b049945113860628ea43dc19110f53b9e43e88971ea63cec7a786f524cd267e773928d133e444a997c45d2149444e852845d1e29267e060932e83fb13940fe899f06060c040ae41fd858a01940fe80bb22260572997d28d1ebd4cb615f86430cf14a36773846108b64cb4786428d857a0a3246ac67f112a235492d928d0da14cb677380c126594a363c6928ca65b116c7ad532b8d024c52828c065008a0244162806520a20c04889c643222541460b6815d03e24142773cee720e94ca618f8282a647219c3ec531781d206d490053038b2e4c0a773d31708c2138422c807108a618c43148efd1dfe3b9c37a84c5171a3bec2ed92670f1e49b298bc459018218a498b8f531ea23cec37a867f0c0e44a416c869d26523d3a98bc45909c2030403884530c8a18c4314841b1ea63d447a08f3b0dea131433f9129008a0b147a780910bb605b427a88991126236498b86cf1e6e0be49915329901a499a993c1b3256d4c9602282f2a64707c44cf5099880e088a45cc8b9213206747ef509991723e7a7b5c28121312b560088ad494cf01547b58a0a832b02640ca8a66a64307dc577801903194c7e24d84ad0d79078e0f18188a03f407c0d18faaa63b00e498dd16709e5163e129858ea5ef125c97b5319899647ca98bc4c3262b162c42f531388b613ca988c45b24094c3e2cd8f5ca4cf176c933530d8ece45ba985c1c101354c262a5871ca60f00540148282a60b139405f530381d20632980c497094a1afa97fc3f1139d0c9e3a28326a5fb04e41a0529786b24a5a56cc4cf15b14ace1908284a3db0d248f647e189a21f8230ac4810c29401652992b287470bfc802438787460e1a572c46115c947be03591eea3870d248e152fb8e461d32405c02f1015269e17289a6a3af0d648eb51f7899a47da931c72724c5410e0289042a3030d2c8c051d987da47627ecc5931fb123464688430a5f313940fe8401017d4a461e19290a5470f149515247809a491a098c35d02612af63478abca5ef129435e44a7894e13ca3c2c7850509129e2538430a5eb19d433d91ef0c954bce09782068b6b1e3c2da52f187e60c32977c359082d4bb63ea880283cb06b40f292b707e2093a5bacb750dc94bae40887f9126549be027926e8fcb106c3f24919809a2462082c14302092bce2368af2a38b11fc8e252e980ba4872973c4c108be4952972c1b106e207940c252e383ce165c0d88186a5c31a2437452df8c622c4c2e652dd8c9619d296dc15d01214b6626a8450a5af116c87f52d5821a00aa969c54d08ea113a88dc07122354afe26192bea5a3015c7ed49c7884e271a427c4d9109d44560c89114a59f12044c9498f8366263a430c861117e183a966c47b11ad4b2e7b987ea90ef01c443b52c9898a1bd427952c788fa189c52b51838b2e460a962c04d097611f430f843aa58712ec23492c18c3e10da95fc5db09e14af62a6857ca577012405451479eda1aea7acd14711011bb61de8f588dcf1bb425286e6a57312fc05452b781d20612316c42500ea18b295ac54f0b994ace3d183b507ee0f62958c731062d2d9e398838b02492d8e0cb8f6296bf16947ee4ad1852e1b1c85f412584da0c5206bc125001e04945b380d715a21f0c3df8b5f0cd62d8a957c57102314ab6094814ca557142442652a980f60ada953c29105614a963968316a5470d64950c741064d285e04b8095142d4a7e3ad836ea53b10043d1529b87f21baa94cc4c7087f10fc585500589a6401458d480789a6201a47dc47111f5123e247817ea52f0fd42095295a2960542949c35f06513dce2668f72891f123c05852918e8e045c8ca49b18b46169c4d8528f878e1052946c5d70ba14a2e1b88306a473016491c521f89a2487a943c04b250d4a2625586eea50f0b9c05452858dbe1c0a941c367059149ce02e845f24e54a0619f82c8a4e749cc471526d80e2226493688d909261b32599c4dd1665201e40380b2a4ff0b4c0c7809e83a712ac015405f80be074c0584b47968e01fa93ec3f709ca1e8a505c00d1415201e40388d90da149ee2659254a4f31354239927780d6114a93ac4c700ae13cc939d173010149c622f88e322e62a520f0c0ed03c2061a937c321050518a603888fa8c3318a430c871ca4db138444c889311b2223c2d985af039a14fc05f845705f218c4369526b846e02fa934c1ef0a9a02fc22b85cf05f218c43c686d2a4cf130c27a47ff85fe1ffa851c4c50986428a8c5c49b23154996023843ca4c70d2c18c526187d6218a92fc2930c6f17b431b525d87921e2a92dc4c50dea13d2880c2431f6127ce04b859b06e627ca4bdc4cd12f5295e25a8a56a1f713142794b898cfe1a145c44b798c4212fc1758b789ee7018486d88831ee602ca3edc03f220221fc3ed88d30c0e094c16c868121f60b44350831106da1dd41ed5259806611842175257807210ba4bdc88321b601844bd80b123f3) (ReplayFast.packedGroup 6 0x10ca7cac12f1f29278e38b89e2a6d33f040cd8f9ea6cf0c9c95086b8a6cb09ac53b41c183820272875c32121d54d8e77481931dc543ae02790eaa6c3424c0cd9008a2c345840c5524f879a047a142c28515aa493a9afd093034240b2875c431085e17ec29090ea93bb2b544ee52d980d611cc96c535d8bbe476e26091daa6b70a7c1518340a6b3214407e842ea62f135498b534b86a6015c54e80b105224d2a9abc7350f0d4d5607481ad03154af623a92bca22344440c353539f3203ac8cd5351890e135c2f091b4a57b178c95e534f807202743fb887d08621fd444a87f31106436c9039227268248829a6d0db11064d028f8c68723e148fe4c38039249648fa9a5c12707de45329a4ce7f0f8639529a3c4d1168d4d160c99008a337462c8cd534382ca3cda9a0d32126714cfe190926f004a059408c533d8422086c5a3533b85ae415a87dc6f721f547d6269858b03ae47d299cd1f7244644d457b8297217e4cde8af8b5ea66b0fdc375533380d616a2587c1b5161d47c601c91f0a6432bdc36391f68beb10a42fa84b2875706841d5531d8252411a98bc4710a0d492e04e87f5112a1fcc86d84c724962c0c10a9220a62b220c3f94b0b898e225444988970fea436c1598b0b160608347e443ab8ef6101c1d547d785be1f5a91bc355246d2b7637c86a289df176427741e783ce2b7296dc06b08a92d1e02b8b468a5f0c84297524f8772062a87fd2db119514be297926e8d47181c35190fe9f7f11d47df524b930e298c7e45227898e4c6a907c67f0dea1a7a902c67f0dea1a728f8c4d322cf0bfc477c8ef0139439e987818ca19b47c4279508b8cf619e42f7862ea02b189430b871c9fb3059c29d85849e6f0c8498b43258e9e0c9429d87489e4b065c04d4efd8dea131498d4ef78c6219da5c4c5972641016602c90749563059449d49cf87e20ecc4e7499f8b0a14cc2a8436b8ea60daa4c7c45d15292306866807e8d0b17b4397860d22e2230202dc193249e016a0fec6850b12217a02dc1932115016602c80390836016c22c846108b607f477b8efd00e21384229924b223618c477d8eff1e4a0b7c2c8c67f0dea02743fd87f30fea23648fe88950d9a168427a41fd818e016402d845903fa263c20d907d133e2b143fa88950ff623643f984c309c2019422986311562407437a8590956301644c7907d133e2b143fa88950df2499a4cfd12920f5263e02d845b20d907f688d80c700b6116c99a86f900b2016c22d901500724cd416f809d0fea22540fe926720dd07f602c805b08b64cd401c809903fa40cc30382e3013a1fec46990e68b2319fc8fe859124b5234618d836a8d9f131436745918b421b32072c0e501c616420fec06503fa24ea02dd07d0df2016483e88d105be016c98e48d185be00e444d911b20d9226e8b39204906f0d641a041ef89ca07bc05f47958a760c9408f46cf8cfe1b3a02cc0590ebb030c7a6468382c206ec190811c8c5b1a0c5c445ab883612522c6c2f307b9016602c90748a5f0094900452387ee1e8a12ac13f0556489a031c5331fb10166031899f1e6e095402c805b898a1304839807109862e348414059a0fa095402c805a83e31bd433f860705b22342041d20f21fd016e3ae889510a243fc81b4059a02e41f412a858d00963be420d8095131e225444c8893112e226c42888d9056620dc92c852120fe016402d8fb901d206cc50d89dd063e01748fe8587230e07c4316906c80b719fc83d93151fd9016633f86f5006610c42fe860324b2106c0a18523266e3f1c83d808300e2138423a805900b6176c22991fd0c62162436687110f2a16ac2978862931f4afc279888d8dea420a2c6d0171df216343aec4f30dea41fa2c6c033112a225c42882b30862180c2fe875d1f72263c44a885124b2106c24a858d1fd91d7688c93368b23164444642559df241f412a911b202e1d7436193392666225442890ff156240ca99cc6c304c24ce495f907aa6731d748368ab1806622544288431112e0acc449888300ba49549748081125a0a4c0a38ab0a667177c9144255a5a63be483e901704aa130483642558d86177c914859f20da1a04019889510a210c492c88970566224c4418847266647cc92a92e90d2e04a486a915f04a94cde0a192e920d915262a4871c86fb1dbc1be5335a23641c27ecc0eb1fb14cce019889510a210c492c88970566224c44184c124e64ba48f99255028243548af892ca663063c08e532ba4c222ba593c3cf023914462888b26a653142c82592329e4b01c426284c3171a3c92989c67f0d3d44863cc8772a1d70484012828aa19b03dc3e850518366433279bc06301bd3cb68a791a291771cbc322d0c3217e453c45d40638182018a0b1c1630c89018e0318f5e9dcf0f34144493b808a123449d487f867a4482351c87f11a61a8a408c84722551d7626084c320dd0b06408810680c703040318f6285770b0415d834082db1cb48f6406382da267c7a480631e8243fc43e889709821be498945a9891a3f82031c2c5008a05b47a484c11e7601944cf848d0122018c37a8f5303fa16a495f8f4e80c70b14032848d1fc23cb401e816d1e9213044cf841b2626225444c889310a22364441920d0862149429185fb0bfa16a40318f528b53224c162804500ca1234048841b09ce41440fe8f3726563d3a222c1b50315)) (q (ReplayFast.packedGroup 6 0x105a4afc3eb12bd035e4be80d7005550a64b5896d00554a262509288a22f505488b54278e4a1cac675542586aa0a4415a54239a02169c6eb542186aa2caaa0fcdbf0cf5507625f86b6a837091c20a5419a7ca0372a0bd05d03463ee2780cee31d9e066c7805415892e126c2e8541384620fd4101540ba81631caa08c3f3054620daa07c231280950363de8ce699ab1eec66a540b989e31ac8ce8c6084b309641434fc1891a05ba0ccc1991f823fcc0cb8f54a6e30a4491b519d85224dc41aa8725233940be269867f205d3f762d68fdc995b0b2c65654098c4219ea66acceb0f8e3352a03cf1d2156117484e42cf8d7a4c7c167540587ea335a498ca6f0872125c24d89308a3f147c3b9871ca8070fdc41b4eb98f621ef475c536987e60a9441b4cd799ae07fa448c89102dd06669b48f3103323ce29b4c1a326d145863d38d8299af45840c24ccd85420a9c9404cc787e20de2363c6c7189a331c2d68cd6989b169c2d28ccc8d8f310461f85a3189919163638644a5ab158c2298550a503044c96a436786ce49140459280a6f711649bd5401892e1ba2585c02d16151a9e353878aa7ff1b7c18353fd8d0e1f8279ac4b70e023cd29fdc2eb050d4d1e0ea93469fb743747ed4f9d80723e747ed53f98cba1612091c061099a048a403c2ff100d272e263887910fa436c4418897226a488c2d284f084f709ec4e553f7871a03ec95853f58ed21e729f9c6fd236143f604a84e721f909d61e5878a84df09d4001826e96871a1c5a153f18be6097a9f7c7130e3218ba9eac12f269b16fc1014f1388863c4a59fc1bf167d36fe19d833505911f963f287df15461fd46df934ca70f44d440491daa69b22548ed522d8326240c3f9922ca57715fc8c2c2ed014a411408e41e78bc6165c0f34dbb809a2bbc25e84e31b752036406925aa28301748c2512f895a3dca893c2d91635445e26b85069bf7181c9c34dc78aa2160a6dfd34d0fe536ee21191410c292bbe24e93d486070c0c5774b578b36166431145178a32145c0c54b3f897e0bb495d4b2b8522445a4e5c35b254126d613d904493631edc7584393874a0e4c6fd497789b6141a4b9c97316ae2cac2d689b492e726c459f85a51395253e4b9894f0b4a25da67ed12f224d33ee67d8dbb19fa16b46e34cfb9b7e33ec2d18d049b7f16942d38dbea77f0e141cf83971c1544369de910d277e39ca9f6c337067e260c0b753eba57e20247ed53e99fb6202493353e7808e11b40358090a78306747e053bd8f1a4f027ecc7b327793c9601a8f248ea31d447ec43258c4a0c923cac04f0f294f960628058a20f03a488351978e66465a073c06701cd2b362668acca4d3137493441098076042258bc4e3162d430604b90c0a4db133c93653e38ed212ca9a4d3491d054f863f989aa906720cc4d545358a6a188a9efd0db11064ce28bac4c700ae45d491453dd8b4a4242091c6eb0dca0be43188122a7b717ec1558fbe8d9f1bd4367524d88de49329a7c45b269d226e01c845b11354f660268d8ca7af1bd423082ff237d45ce27991731f914f56348861496b700cc159887d16b6480a925c02d24954f4e437800d1b194616260845f23094f465ba8304a79f190413293cd8dca2dd452253cb8aa648aa9e4c4a50d6d4f1e22e8f72930701444c151f988fa213a8b3c471109d40be16f9166816f126c24b80b723f2488a7f3cfe720ca075c7bd4ee79dce0a1a5c8c6df17210b8681782e0a78b4efc88693c3a77e4f0a9e0d3c5221a4efc9e053c58f5e1edc3d48e74a7871f0c76153bf8f921ecc9df53c18f5e1e9c73853bf8f7e3b029dec7a70f6239929b5c3611f41028601c936b01414eee17190308ffb00e43fe8432930711ec29c8a6e86e7166c1b947e9806a260c3f48f24918300bc46053b98bde2daa9dbc05901b14ed627186e8a76706dc943530580ca4c129d8c1cf22694ebe093926124814eb618b81a7104e2152931c0fb24c54eae18a918d0569465e1a48101063132762f6919698c74bdc375438798c60e1c64e8c8d070a323a64ec397071632729d4d3a92756398c3db8eaea7571ed43e68e76a7531f243e387af1ccd4e9e027832105154e9634585f890232044400503f808a40fc04845bd8b7a16dc25953a38372037209ac51d026a03c28d3d1a725cd4e861fb83f10ee54e7e03884e108a505fe410817e8b1f435c2c7539d837a3ec2467c09509ce233c5774a9d898e2a7223ac4750c8219e29cdc5250c894e661a492949b1b12ec6c65397890218aa6c6c61f1b19265e4cb8aeea72b432433c4673806619ca9c9c4bb0c3e1ada539c2e90c4229ca91fc461247d4e4616d91f0a71f193c2c04205806a08129c6c05927170bb495c538983263ffa9c3c2e3235220e641c9204888b064c7f1437381d20dcc222538585be24fa9c1c7450e393bf61718efca703189c9bfc0510a72120421e526f83263fe247ec02d0642013c02e8a9500fe0aac09f88fd24dd4df602e88e322e63f1a9bdc521248d4de62e885530ba94dde0fb80bea6d74dac3fb45898b12150a8b5c59703ee45aa339c05d08b62254449889710a2220c159843125ce02042fd8631055619ca825d04b0a4d4b0625d848125814dd62ef86f709e93cbe22e8f2ea6e703a4222537186aa0ac29b7c5df09e94db6506826b144d2036406920483e300fc0f8536b90fa) (q (ReplayFast.packedGroup 6 0x1b1e1e183c50e8a19741e080a9059e10e4327862f27de17c467e85412866173c1fb93b50f3d15062cf910b19f50a7e22a941b078a0f0402087450cba087c08a810d064215944eb8161022615e41ae83f3053e024c04b849f1336285ca1982cf087225cc9f787a088ab506c1e283c100821d1432e821f022a0434190856513ae05940b083c3022615e41d6835d0a821ddc363936928220a7c22a849f133625ac4a78439280d1b1e1e183c506421d1432e83c1111a510452682cf0a0e136426b86c6949b125c24d849d096e173432786e90d8f401436390551ec250fc17190b8911b19741e183c101be2cfc054864f092e126c24e85cd0dd2401436390b9111a42ca14fc3f328220a7a4ebc42308521264167862e91bb0374a2080d4913b4f9484f4777843e0fd40b0942a8a831594079865d197a330c6688ce7194e3324395875b0a1648cc44e8ecb11ba2d7c2f58c470962504c327859f19be110c2a0421f8082506c1e083c3075a0d7489682810aee15941239169043e02a424b849b0b96105c1fa81890eed087e1ae8247283601042bb856522d20f0c10f9169225a105c1fa86270b9e2244363909c843f091ca0d85770aca0f0c09f84051e9a50dc4d587f9106a405c113821f039a31342e7907a91731a24631489198de3d5a415c8b91e723cc40c88f3e8a2f3b1c7af84611ead042e3b590f8811304ac2d281dd105a20ac45488670a861c344af404180820454290813f048e02247a68fb90622405c01a819d25d6042a044d41b0782091c0208115248a04c41ae816f01120964a018ad50ad615643a383c3075a246405480c10a7a125c24d940f0a2e17543bbd07b1fda3ee480b81910d8d1b6691580dc888b126c24b83f507ee175212dc42d1d31010612d8165008110f60648058808310f422280410db24f947a646d9848e1b64a0d825b06420434222804107820f0c1d6940f256e1ddc7a28f3f1e523ce40e790d119fd1dde123941b04b6044c1e083c3015212e406e443d9f82096c089843d20c51b667e0825b022610f4a0d8321088a01041e083c3075a149c054849b26e6418c05484b9048e04fc9f286d920ae40b485a90091f2600fc0e7869b02ca3c7a34dc4c70d351b66123813f0c0e403c8278fe31ef2131c0e781651de200cc34dc461168d149e7b18f570c0e3d1212dc25b008241f228fc2d9206d096e1ae824702de022444892451f82506c1e083c3075a0f14293873b0aee1594195841715aa0a1c1fa83f7030a096c2e7851f23de1a6c67d943f200e40ac0c88fd28d370d7420b83f707ea173c1f986d90d361ddc83d85dd202d1dde71d82cb1bcd1b6636c877719b91b661ae841707e61a5c36c86530eee331465f8ccb149a338a3bbcfb9202e06447f646d99c9e0b2c6fc452786ba091c0b7808900f2224492284451f820104a0d83c107860eb41e286770cf64da48b486d90eee149c63089d71bde0b2c72249d793ae3ae46bc49d78e42275c75c8de698c33a6c75b8d871be21c944eb45278d36149c7488e9d085a418a293cd590e4609a41aa93710e9a37946f0842d0a4d1dde2bd83c107860eb41e283811e9a105c1fa867b22d219dc9b480cf01521c0ca0a90e30aa21c5c1958261281631843bb8dad1b6a3714a11842d21391dde39187770e9a0d5451f8db98f4e354236cc24722d20224282942d0bd21c0c1fa93050db2036c4bf849b01511dde3bb8db71acf1e9c6dc477791d214243bb8daf1b3e376421691d91f8a0644810477791d214243d38777082e36841fa895f1acd31866e58dc90f4e3732222cfc128360f041e1835d2886091ca228445248a31840b74c6f9f8a06748104c6180f219dc9b4943718e631bc6278c610e46275aa1bd017268b06747dc44458082506c1ae83210a52111483e4dc1a68a40b2294c24701164c02222cfc1022610f4a0d8321021a03cca228247288601041e083c3075a0f141ae85291b82111433d4dc1864602641e183ad01be036c635809524de4adca1b84b0888b45a4282841707ea4adc9378dc10c0e11148074dc19b923ae46e0543787ea50da635c05901b514a66398c6918de31ac6278723085a0d543a688eb103214a2a22c0412875149e47888eb117e2064307870f0a4d2d8e7ea8b632011510ea0d944306ba091c0b783210aca15dc04c804107820f0c1d683c528560fd41fb92b70b9e33f467d9433287d510e0b4873b0082506c1e083c3075a0f141ae85770aca0594195804501162b5412c9403106e0fd40c285cf11721b1ca1f82df210150fe6368c750f5631da28fc4a3094a147a7e0d41b08b201041e083c31f8240dc83e84810fb6418a7e0d43f28360d741908fc0a88312e4054543f88b2010409f816902c2121c83e8ef91f7241d401786f90902418c02c8f8122e7131c8b9543d80b2419a99dd43d05c64ceaa1ec2df20ad50ee16f907c9ebb1ef43d58dd689634dcc1b98f5c83a712c40e944af895e12a40154d679a0a1e9c6814d599ab20b2c6b35437885220dc560825d00554c066df84168083506c1e183c1286e4c0402092b8a603506c1e283c1286e091c98086b906ba1c0420b83f507e650e606d8087017d50de123835d28360f141e086b90e0250d24bfc97f0bd149be9379020a86b037c59f816ea86740ac7b08193200d50c624c84ab0d7d50be0c48134a85b092c20b542b86ba) (ReplayFast.packedGroup 6 0x1502526c3510e4a084c8e1915703b5285e1fb8a4493af50e406f499b8e4a142c45e497f86be1cec3c2904492e7465c8ab91c092d716542e5494f82520542498c3c3252d23de12180a50395056e020836302b645a245cc07b0291229639d9292911b1cec1af832a827704ec90b486f821e0f0c39d885690cb22fc4294849824e08548e048378252142c080854522b2053a1dfc73104d648bc15a437b877e0dea40cd3f514a61af2405c11b023e0c840e347db898e131479546d988ba495230dc2d723e1184626b8a5a82f7440c9bd880a821b038c16c82530fba04343ea8801109202c40bd82d08af74ef49e28e788a8311ec21d452d91ee261a28fc46f273d12c6016809d14c6263a257c46124e911563498702889b435c90c44458986176427a86110b610a7e2e3840302721e8438d8550839321bc006846b089e1274348843908761454311417d88c200cc02b84c70d2e13cc8df917324ea224c148835321b62cac058883d02270fbc0939150821b211c12984950fa605f4168406f88c245ca020c35d28360f141d683c3078201bc0868041048e05bc089832111ba105c2f983f507ee28ec0e4891925720a069f2906283934adc06f8983090e09740e48c6d1eba31d20e4c51f0a82115422e8db11b5a1e9c6d741358b822912078c6e90f3d01060b48040810f0b7c7a34041821a01bc020874528360f041e183ad06ba0a7c1908281011a021c0e480930152126424d84171ed60fd40788189026a15ea13cc03910ca10ca0e4c087011a0d742f9844d28360a7c190810d00de01043a283c3075a105c1fa83f70db2007c07881c90af620ac222851d0312478c27b859b04f103c628c84af01e111361ae941b053e0c8422680410e8a0f1404384b10a52003c7b54529884e108c29e44b1875a0c843a283c30a3203c42578416859f0b3c6698cd519a10b3e1678ceb0f823392257c3f5031214f42cd861a889b0d74a0d829f06420104140810d00de0f041e183ad089a024c054808d010e126424d84170af63dac1fa942e889b0d74a0d829f0642043403780410e8a0f041e183ad078a17cc04680870af6105c1fa83f7114a074c09a851d23c606242cd8445248609e68a292d483a70a0413c874503a50726086806f28360c84046857b010e010414082790e8a0f0c1d683c50392111488b844d03a73dac0e984af04f911362bd81350a3a0624862849b262d111604380db287228ec98284a10aa214747b542cf8f8e503214fc04106ba0594896427d8ee6271a086c35d0082043413e8528821b043414f824b0082506c1e083c3075a0d743ed811328360f041e1835d088a04361ae941b07860f04020824b053e0434896855f050205bc258882b153215d4020874528360f0c1d681890b32166c8a2852c821b15d4a0d83210226092c2b580410e8a0d7420b83f507ee14b42f7810d0c5e157c498410d80820d74125941b078a0f043a2856b0642105c1f9852d0bde0fdc1fa833b021a044c40c88b927e21af4167864b089a074a40cd41b07820f1498f92f70496127c24c84b712fe500c666852c8fb744b42af816f050212c44158fad1532478a3bbc42309321af431746d9830a20aa222c50502ca092c20b80df0abe1114054452d80de19e2258c0cf0152105c222c4450bd10a7e14f835d049617ca14fd41b078612c4628829f0aea31f214fc24b0ad6506c1e18c7f00de321c1e28c890e421b1c475881911d23b2c1ae86d9233e01e40b7855f01e63204285852d08ba2a3414f8c368db30f141e18c89051e500c3d38c8a896312c4037941b07860eb41e2835d0db11d7ea13872119891b66125841707ee1b643af87a719591d7e1658caa8db30b2c65444b180de506c1e083c3078a0d74258824b18ea31cc20b83f70f4e31da2f9c3f3082d12c62b5806f28360f041d683c507020d742588d4f1baa36dc6cf87250496105c8b483f51bb2340c3af86d8896301bca0d83c1096217cc3bb855f1b791dde037941b07820d741d68d9d0eb61ddc12583811532375c680895f10d222a47ee45f38496506c1e083ad06ba17cc3d391691b4117ce258941b07820d742f98db90eef092c8b445f38eb61caca0d83810be61b664af886923661b1e1aa874c8be7506c1e0835d0d8e1e9c2f946c784960d748b445f384962a6468244b18ad601bca0d83c1075a35246da8d9b06aa1d6c6b3856b28360eb41e08d9b07020d74a01855f053e0a3c6d98cf907d6257c0959322853f092c54c406f8aee01ba12ecf4d043f0b5c81b406fa8360f141e080410e8a197410f8115021a0c842b289d702c20f0c1d6835d053e0fd4a078837012a01bc05e928104ba12c4a0980630e3a16548b485ca8a8340949c48f5a8a3f4d8c7674455a4de3d5a14fc29f08aa506c1e080410cba087c08a810d064215940b281610786044c2bc83ad256e1b1c24b851f23624ae406f451fa8360f0c1e080410af2087c0898321022a05840b2856508aa0eb495b810d053e1b1c24b849b0b9a127436c865d0c9e1ba428f8cfd200a33ea28fc0410af2506c10f8113022a043419081610aca115414f83ad07864adc36384970e8a0f041e281650936173436c849f0cba275c2fd813f123212e431793ef0be64a042a080550a3e42d478f8ae5213d147e190851e8db350cc78e9055167e246425c90b9213a1b643ed845d2155)))) (q (q (ReplayFast.packedGroup 6 0x307c62d4c1586620a4c14b8bdb1aa51d7e2cf84b3004e005408c8529182a308c3af82931402255462f89d898471ef44a4475f8ebe27244e98c5f13411d7e09388e124c21d7c9204c15936e27b44bc8935052623825f4c7690ed61c4c38d86dd18861e6449ec4b315c2009c00a85510aff0464294857e8e1f0fdc4f58da922fe104419b82090e321dac3b48c350ec2227c20a8247046a24141a1824d04160c3c6d6870f0dba310c49e84b28e1f0fdc6d4830f13d6227c20a820b049a091c11a8411068645fc482833704121c643b58769186a36b438787610a46167c62c86af127a12cc2e284e5061a2fa46118c1519c230947508c2781f647925f4cd1517d2357260acc91182a1ef46134c91984632443de8cf519c5324669b8d7b1bd236cc667493d93022dcc5bb893d150e317e1ca8cf498b31c0c2818676986b1b5c8e7864b084a13745e5c4b318ee2df635787028e1f0fdc6d489eb113e10541238235120a10441a1824d04160c3c387864d1b591c3e35582090ec21da43b583f71b5227ac44f917f082a091c11a890508220d0c19b824d061e1c3c29187030c9a032c0688c77061a0bdc5b989bd13ea24f4543826119791c3e0c486d7188623144c08b7316ee0e5462c420987ee36a44f5889f082a091c11a890508220d0c126820b061e1e845c8879f0b3e478c36b870f1b5a2f2c2fd820916fa30d470e8ce1184a34fc75d8c230e5a05d407d93ac986b30d462c8395071e325a62cc7bd1fe634dc0ba8cce986b338c6a08df51b66309a611c38d071e338a5becc351ab91c3e1fb8da913d6227c8bf8415048e08d44828b910f3e310c3d0841106860934105830f0e1e2df4104865f184633c45e48d651ab635545f3c29717cd308e1498bbf184638d45fd8ddf00f6049c1f7929498470a4c6118dfd17c2382c03d81270e4246b43a64c2397ce30865fa8c138f7a2ff25f3c12723022f1c47480fb022631ea5edc0fb178f46048d5814c977f34246918c3b176a34941d38cf496fb1b0c5df8b7d1a12348c68f8c3b176a24b413588c722aa498a5bec2930d862f1c7228bfb1bbe24b40938b7c978f1b0c5e38e05125a1c8c7964bc78d862f1c5ed4b7d87de2df25edc2930d862fdc5ed8923125a0fbc46288cd0b82218c5e6c12b17e52f1e149918111d2453c089892d1bb92efe6788bc91aca356c6aa882f8e4e0a5c08991a28e1f0fdc8d083f71b520c3c4f5889f082a082c126824708220d0c5c8879f0f42167c8bf8235120a1b0c5df8bc718860bd417880a324ba2af438788c50052271c3128cd28e1f098414983eb0b3e17040858bcd0e3e1894387882f024e45444268319062a03ec908482f9846304c3de8c208e1f2f9c1f5812710c60ccc46688af105e18d40ee870f02ea150c6484bcd852624b44669261024e04ac5e68be29887029c35782f4979b24b48a788e9118e45541358731062a0e348c08baa978f0fac5e38c35188631746ab8bcd052e36da621c3eb18862e5c6288127052e32b2621c38d20b92f1e6298bc71abe310c6a94c35986a4172621c29711c130d61c6838f18be082462c4bbf977e30d467b8cef175e307e1c68cf4977f307c66c8bbf178634f462480fb0d5608241c68d4718864a925dfc727177e310469a8bbd071a1aac07d83171887215441381ab01320bd25dfcbbf18860824689c7bd18952efe1c687bd19ea2efc1048bc499eb1c9c07d89a32301336668b8d111a26082462dc7bd1a31307e49688c7229e45544748c1f25f6345a60fc73104d60c541c6918118912f2e3cf86d70f42167c5c88dad179634fc67a8d15188a34ec135905e9797307c62d8d5d1796361407d93f7024e457260fcbe91b6a3acc60f8ded1b6633626dac3eb1b6a37cc6708c25052236de9fb812721c936d61358cbd20be2ea265ec3eb024e417c65e8c8497d3376c70e8c9717d236ce14888e09b5b36b47038bf91c9232946b18e3d024e1c9c07d814d0f7a205472591550ec2082418c826b1c8536b64828d209b530d641e084109b4f1b9415286ea9b4b0f8c148834d2021368634486fb0dc915262c2857d0e9e15226cfc12f282536761a48b7c99d7011c5374cdf99d6337a6cdc551248617426c3c2d70383131c0e04d799d4e3aa43df8e608c8f11dc32392769acf09240484197832e3fb26acc0d31dc535267fe845d2005341638084d508e246c2681c2df244d34067578eb10f7e399a67fc4b721dd33ee19c8335040d1ac608183168d4b1a9435884b299f30f5c1cd905c99d733ac6d387a71b4933ae3d987ad1ba9337e6ec8da90f7e375a66ed24f023533560df928699a70d641b0828899a312ac24c82ed19861af2666cf2d217d33262bb8090998b15cc5614cc38efe1e044e343a385ae0e8a65fc2970d9642fa65ec291195b218c47a9180994f0fac1b781dd105e21aa645c3f5040d1b4e3c78ad90da6124c31885af0a7e4b6a21bc4b5086d043601d810c990f0bfc16c910498c7138c43c912f18c523be33f84c705be0bfc4778003000211348954c7f80d611e4048458f85fe4864626858e8a37146c2e0859c98fb1d6c4af4c7789ae13f42594c6f922a487a0bfc17f1001318e22d887910fa25ec44b85d723b5318623d862a989b118402b8b5b10064862324c4b721e9114e03a864908a5311e37e86ea96570174965808094c70c845394a5b896a) (ReplayFast.packedGroup 6 0x105c19c894b02a61b5405c8cd71916009c2e188c518ee029c06d40b982a61b7c11a83f7082e252c1b083430672052421a8209078e0ebc6d480b902da1e842e185c7171207bc19786df0dae231401380150846046422a898112ea242c4ae8c1f12c204a41f48cac88ab20ac17693e51f8a40840c88ff883df0fdc6d48209075e0f1c21a8235082e0ce41b08153017205b43d085c70b7e170c2cf894b06ca0e0422a88c5151e25144c48b51167203ec0f7445581720fdc11a8417065f13f405386af01be4c941b0833702ad0c36398826b275505b636e86d50ed61e6422a820282a708d41fb841706ca10d410483c71b52148c3cf8d9702a6171c3898027002a15fa0a4c16d029208d41fb841712960d841a18339086a08241e483c7075e0e046d4830d0ed61da41978207040602e405e8455831627cc008802509fa029c35780df05e628bc048432f87ee052411a841702da0d0c21a8209078e0ebc1c08da90f32054c4918a6d19ea2592186c7a10f3e170c2df85c7061a2f8449188c5014e1abc4d68a76861b2df46468e031c02086c09485bc82db0fdc0a48235082e0d9421a8209078e0ebc1c08da91c122fec65480fb02da1e842cf85bf0b8e390471c81ef843647920b6c20907020fdc0a48235082e0d0c1b28da9075e38241e48e530e5a10d45fd83c7195203ec18b884d229e2adc1b08d6512960cdc19c87190ed61da461a8e4902a61b0c3cc88c5125a081c10184fd014e391405c818b01be197c008809082a71da43b5823507ee105c4a585230b922f2a0a4c20907920f1c1d7838107ee36a4186815302da382455b8d231952394c55a8349041a049c07d92a5109a2154512814900f20cbc38c876b0ed20edc6ef8a5f1c921b5c8e78c3518ee0cdc153870322d207bc17680d8876f1b7c2918c770e061abc8658308865f2e443cf8ddf0dae297c724416d82a60fdc10483c9078e0ebc1c08da902da19743358669076e0cc419781271a1233c461d8d1b1a3e03ec03d83be876f0d94334866b0cba45a410583f7076e356c5368e0b14d637f4702835300f61ca40a88813102a453c45b892d0d86148c3cf87550ed61da43be8c7708a90ede3af870f076e1cc43968e468e1f0d2464f870f1c611d7e1a48c551ac21c3e07d915d25610ede1a4829300f605449d5881504d645546518e4701f64a920b6c65d0cd619a43298d631c66381c6908ca51c96390c03d826b01f6049c0b64153861a0fdc21a8209075e2fec0a9865317f1054e10483af07ee10d41868bfb06ca45a41268bf51b522f845da83c7173e0f245fe872d076e2fbc1c0870f0b4a2fcc2ab81528e1f08241d783f7086a36a45f08bb5061a2fec1e38b9f07922ff4396836522d209345fa83b717de0e043af8557179a1c3a3afcbef17fa2e7c5f0815397e2054c3358bc882a7040c39683470d62215432e88a117ee10b40a9470f8aae19743358bf317ee2f24221925f22be151a1dbc5610ada2fcc5f8812b0b4a040c823430d87ee10d410483c9078e0ebc6d4830d17221e7c36b83b704160934610838106ae1c3c6468ca518762f9c63d470f86ae16f4093893c8b7b0d5c4178e0b0f7a380a1dbc3f7086a0c343cf86d717221e8410483c9078e0ebc1c08da9082e0d0c1b089210ebe14141db870f0b7a230c4d2475f96fa32343af8e0296fb33d465587bd1941297e14b81129243248c5cf89210b7a1d7c5fa45bd8daa14142de80a7132e036a21ac24721d90c3610483af07ee36a4186834b06ae2f82186c7690ed61c6410483c9078e0ebc1c083f71b520c34282824d082e0edc19b8361186a1c3c52f8bc917c21c9c491876b0e9a29dc475826104d645545fb86b10d564fbc5f88703086a231252fc8c3127b33d468448c3841a049c4178d5b1c161c8476e814d02a203f403d8dff0ace37f2387cc8d173e329461d8c5505261c9c3a68a7711d209ac0898ca318f61aac942430d84120f241e383af07020fdc6d4830d0ebe2e7c61d82150e1d1d7e4618bb504221d7a461c21b11850c3610483af078e328468e8bf5041a0c32461c7bd1a4a382c093882f8e4e297a387c74b04120f241e383af07ee36a45df882f061b08241e383af07ee36a4461420987ee36a420a8411061e227c105824d048e08d41a1890504121d84186870f177e20bc461ce0319422fd407d8127178d20be3af87bd19551d7e609812717b61ef4705470f9c1232a472983a720b90c3638782090ed21dac389871b07ee36a44f5889f22fe10541238235120a10441a18339049a0c3c186875f0a461b74621893c8ebf1dac0c487610ed21d543cc875f01a231dc0138015131204640cc475f83121c0c34986ab0ebe31746248cdb19322eac149826b0bda1cc460a88c30c191d7e417875e91c3049c653482f872a0e34712475f9fe605d469e8d171786351c39893f724121df2186c70f07ee27ac6d4917f08220cdc104876b0ed21d84389889f082a091c11a834306720934187840517d2148c18684fd16f90c362cf89050312082c3af84f70b8a1394381830d0d5620bc4708ba718462ef43de8bc4984705d47f94ba7872a0e345f648e1972e2e9c5d68b9d04d60e3c53b482f91c220bc68983eb024e307c8a888e90e9a46043918c94983f0a4c14b8c50982b049c930482f990631044178c9291c330544708c1f1a2234bc1c68c26983f)) (q (ReplayFast.packedGroup 6 0x209c39683f70ed61e7c50b859f0b8247943de81ab0efa34c404c86930e720bcc55e810a815b0fdc21a8da90412002c079800f0ed62e4450b859f0b82028c10580b902920f241c082d302a2054c056890f17622f141f4817902ee0694952884d10aa48e441381ab059a00b48bb8986834b0d2c1a38bc30cd62eba0bcc1a7253d02b600580f3001e285c2cf85c10146082c0a483f7086a08241e4838107d605d40568099034a208c284882918fa07740958c10815b0fdc007876b0f3e1bfc05641538146003c50b85970292054c0ba81791ab202b20bcc0cd1dbd054e1fb82090146103400784a3142e17043b5879f0dae01cc05c843517822eec0a980ad02db033477c41538a06034c5db80e788863c32056c3f7086a02e40078a170b821dac3cf86d700160824051840d17221b741e3824d1b52484c06c81191582039c0128341116e0aa2005c3f70412028c206800f0946285c2e0876b0f3e1b5c03980b90b3e0f242cb824d0416052421a83811b520b4c378815302da01e4066800b015a05440bc8bbd178a2f045dd87bd1786077c7e78fcb1e62110c44d8bb709063f120efc19702063d6c5dc84430ada2eda0a8cbe3176604ac42440ad815a03fc7dc819701fa05440bcc1750d5d054668a8d0f1a3234343de8f5b1a2e110c2b68d0a81ff344470d8175024e21aa056c0fb1f7100ee8f28d0680170fdc007876b0f3e1b5c5c88a170b3e1704051824d041602e40a4843504120f241e383811b52002c63c8c83173630dc644895b190a32041a4812707d61d6c65391e523c205e407f881310523b2c8a881df0a8e0a5414c92ed15ed002e1fb800f0ed61e7c36b8a170b3e028c126820b0172052421a8209078e36a40058c45192e333c5d483490b921712005c14907d208241e3800f142e17041fb859f0146093410580b9086a0f241c08da9052e13dc0a88ba5175a2e744848ba30e5a04ac45091510fb2216c199884d10ce20b445692a5062a077c5af8253007602b494f81790582002a450c3f7086a08241e38da9173a003c50b85c1014609341a388b7172d05460a88c9311420d4c62988b78cda270a450ca5f0b8b204c8f04151824e0d240a844f7987e2e5461c8129273105b60a983f70412028c206800f0946285c2e0876b0f3e1b5c03980b917221b742c386f101b20bb483a906d083a130483e8495112a238c77c407380e6115a0a9c3f7001e1dac37f879e814f0ccc4568546801f003c8d2816c801f082405183f71b520e041d783c70792052405c8153014e10342e286dd01b213f427b800f105f4f8c8e646dd87ee01b436e927c814f0bb406880a70e051d7e1a4882e8d5f3e7c0cb8f388b8b028c06683f70412034c6d48381075e0f1c1e481490172054c126843507ee10343af8ac1078e24ec2e286af05e5171649d83f71b5222842e286fb05e517161fb85230f3e1c0c38d87691d9a1b5429e85c51e6612ca450c48d07ee16142be866b223e23148e685230ed21714259475f8e261e843cf86dd0df64c9495a875e90932ecc4248bec90d71d6c65348498eb61f760ba8ca682a3297c40981508ebf29f424691fe80db01b405f470f80f60c32053c093014e231236ac53d01ce29f42d445c9824e0fa441481df05f6044a2dec8170299069e4358827034d11561a492a4876f21ac41381a9032e069a0b6c3f71b5208241c083af078e0f240a480b90146054c5c88769076d054e0c4824d07ee10d42028027002a04640a9879f0e2614a40b68935136e25e458880fd235d05b622a816c8b6f05d44704455802a009c08c818908aa119c4d7416d9216274c4b0898d12e20d24424810122ae4a920a9c015004e04640c486c30dae1b7c0a9816d08aa260448589d312c2257414b83eb024e0d248a5884888ab3ee40f7c10301fa247a0b6c153002a009c08c816d139226bc29487bd0e7227120b6c015004e04642338981121625844ae8971052e0d242948c150e86233485f897c82a724d45a489b714fe25e45aa8a51024e0a5c1f5834901f604d687292a4814702e41fb8209078e36a420b833706c2054c04982ed0146029c0b687030dbe1b5409a81ef0b6e285a09ac20902a60bb41fb8da9078e0f2405c82e70146029c0b687030dba1b5436f86d70126105c1b28435026a116432f84550b0e285c3b58597091a037405f8a3b27ca006400d8055023217e408587490b7a12043788fc52042426c9be90948b7b2dac84f8ed71dc23c0c7828eed0076038c20e84c10fb915fe0ba82111fbd115636a86df07ee105c1b0833703df2314467801d02ae037209ac7030daa1b7c04983f7082e0d8421a81ef026a2314467801d012203720f7c3f7082e0d9421a858282db024c1fb841706ca0ce421a85030a0a05b437f879f0e261dac3b481ee865f25544b0826b12f905b650b910b0a461c6c3b48ae11b8d054e1fb841706c202e421a815302da140c898832f142e442c29187690dbe2314467801d002a448a197c3f71b5208241e384350172105c1b0836502a605b42819131065e17042828582865f0cbc2559252865f140c63b801d002a07bc048871301aa2e44467879e83df14142818c77004e00542c281190a5105b61fb8417066e02e406f80db02da148c183930482db1b7c4cb41538172127c24c849b093a13f435783b701b6265c38140b984120f1c1d783f7046a) (q (ReplayFast.packedGroup 6 0x1efc3d68d97171d23865718adf0f4e1ef45738d97159d233e83482ff1ef5231621190629187416c203901291732a6405f48b78956126433586650d7522be12684168537228414d8a00914327e41b08ada91371efc3e28b5090d725143df892690cf00742508235017d0a6e3dd89fc81e30a6c07848658ec2271a377c4ab09420a641b085f30ddd21564f5829904820f6a429cb01160a1e9c58441ab8356290a414c829140121263328282905b297453087bb14c9209e4138b769053277c3df89fc904f2dcc3df8ad690472b0c58087bf16091df63be8b8716fe1ecc56d481f839a3f3240bc4ab09520d949d084128e1b1c345c18b7f0f7e2b6a3f3c7e716a22d543dd8b4c902b26344c287bb13111f9e3f38b830f8e2e2a3f3c7c10f7a2dfa3f2ca7f0f722a5a3bec77d0f6e1f245c747dd8fba1edc3e18b928fbb2e1c3d68b828efb2b9c3d78ade8e6301ec4a4470d8e1a2b8c3dd8ade8e1b1f243e18b8a8e171f245a847058e8e14f236ec3610be50e4625483908d2f436c44193208d2b01847ce46458a062b0a306c29d0c95173e6df830484f72a6c4b48009071a09ec53845c986c24c022e2d0e1158d0e0e1c18a15071629c21c1c385070628322e0c5c114220e9455d45c187160e3c51a45438052005431093fa89ef044c41e82b089df116c26687e5135505ae0b5836a866343744c3400992d22a6c1ca8ae2800f0024003881f21b60cc2247c3391219103e17f921487f71be437b90848723009c0c383bb03190dee34484d9188d0cc60e7848e83bb130c27741a783ba069c0d0819f1e610c4e7ed8932859b11ac22742c1832e3d3214cc36122d10a5610691c284131ac410789da83bf0f141ac8fa083bb407c79f41ab94ca1efc53041a7834e4f047aa41a7a03e3cf20a4c5bf0bd104ce1a4873104d60c641df88550662289445c410b824e0f948a840ff86a64bea044c10b0266022407f8c0f06ca10541e483c7075e0f0474a8cc11c6e385407d8455109a142463e8a991a59042e04480ff181e0d946d8810b034e19ac33286591d1e3a1c74485f31bc62b440a488c71d2a45541e283b31c2a38dc1a48b6682931ca434b82970c8a09b40a441a781fe303c6bb835306ca0224099810b1b6217cc6f181a71d2a05dc0a4c1491c2905de396826702ee0c520d3c35307960f146608e1501f6099c1898177a31a4a9a0a4c2cb075a38da085c10b082504ce1c08415011303fc60783650416090411a808902660e040a492ff1c6d05261c08d2d024e33041c683911c2a36c452081a501e635dc7d083531bc605341488113102504ce04480ff181e08d469682411982082c0bb81331c2a29049868e37256e308a099c0ff181e082c1208cc1046a34b40448177024e0d941a480fb029a204c40a915525623a1c099814882ef049c1e283b31c2a38dc1a480fb029a204c40a850922aa05da044c0ff181e08d46968127049a3a141208cc104160d9474a816f1c2a069c0d583ad1c6e0fac0ba8179011203f473e85571cf506ae1b2824119823a5407f8c0f041608d4696812702de38541268e85114a03cc3e08e8f0cd635dc1a9813322b5069e1c083951c6e0fc4208416f869203ec39683a7149d04ce2088fa107be378c148915081ff091c2bb8e8501fe38544378041198204bc0998d2d0b9e39f42d28211205503fe0d3816f1aee0d1c07f83650ae2104c2b28e7b070239f4399831722e221520d3c16f1aee0d1c2bb8e8507e60fd41f88de31a5a38dc14885710aca069c73d8e7d26562d7a0b7c66b1d1e15dc74283650ae2199432c85651cf63a1c7448e7d082e0fcc1fa8de31a5a4cdc56840ff8ae239ec0818cc101fe054e1e5841481ff03cc1b28e9501fe0d1c6bb890d248903fe07f8e870cba3a3c2bb87c11d0903fe73d873301e603fc6bb81ab0cd619647478e890d2a054c130836682a70c5443290c281ff040c660873301e60d94135816f00f2054c14882931bc63a2407f8653062a3a3c42987e70d2a22fc47f860d0e161df20b7c73306ca15940b785771cfa04bc742891d1a5a0e045af83150fce22ba0a9c26b27560e041c781531c6d06ae1c0838f074e38dc660815387e2054a0d3c1270256303c2b28e7c830306041fd837a834b0f3c13d4177862e1c144af4153847a26fa0a4c6651aed04d60a1923082170fcc1f88de31b620b2c71b40ff87e60e0420740b9869a0a4c1358731232502b6241895680e7093420a403b87ee36a41048381078e10d405c80a30416003c50b85c10b3e002c079803b00e630fc5ca91e5187101ce10483c7001e285c2e083f70ed61e7c36b803b086a36a4005811d01e62e442cf80a3049a082c0a483c907020fac0398bad173a2e6c5d48ba311420a5c095813480e701cc0568c7901fe0d5c1a98c9918a615b44e140ff824e17248ad40ad8692115442685c923ca3202039cc9b23ca332a01dc3f7086a36a410483c700160474079800f142e167c1e480a30b821034126820b017205241c080ad00760fac0ba81270fba0774386875b105a205c4548543029a0d2470b403b942e167c2e083f71b5200ec68c91e51a6500ee1fb84a3142e17043b5879f0dae01cc5c8859f1b5200ec07f8d151a1e316c68b856d1a16110c836403b8eb6285c2cf85c1069200ec22a83e9109a042c69b8d2f052e05460949150821711543f388ff10aa) (ReplayFast.packedGroup 6 0x19ac1a2817907ca0f8c4f28b19125e0f5c58643e3885a27c45ae893916620f5e1a6829306db04a422180a6868b27845758af512562bb454f8af9069a0a4c39581290a160f8454441b182161f0c4628bc30361042e3e184050852109c33287370c9e15dc32e87dd163a27e44a08b6f0aba222c1a68293166a2acc285812907c20ccc4568545088624f206bc115011a1f0c46280d7021615a41a2836d0fba15cc32e830886db1f0c46284ab094215746cb8bcb0eaa15dc2b9836d0c9e1974374436d8d860db457e89e115d62bd457686d70e56142c1d0cc9d15f10db61d0842d14aa27c449c836d16610e8652589e5125e2c341b6c07b025236921a2c5730cd62f1457e430996122db42168b2882171f1421289211762294414f8b2d0cd62ec44f6834d0522194c32e866916922d145788bc9088615c431b8935119a211495440d7822a02343e280d7176229444db866b13da2ec43348af1179215c449a812700f6369206bc11501ae042a11fd1df2551042e04687c30852109c3ee8a5d138215a41f18b1d047e2d84332873713f215dc445834d0522250455982130712042c438423f8f86231421681b18ae62bf206bc115011a23140148015003a009c2b981b112da197406b842d0ad225c20d8c115011a007425080bf048619ac2b98505036108ce32e8569045b289c2168a1c8363005400e8cc901b905e64dd842d135d053657c865713c102363df8405003a12844c4870d121a05340468ab70eda2e4405f8405121a0ff43b6889b0e1a24141bf81b703624772046c14d080a1efc1c4817910d608cc44d823f06da1014486870d0852109411690c908020d14518823f118a0c245038505014a016406f86ab011a19da1a2c90d11361014200870d118a12ac24c82d3173e1414184887f060e016482e83370d7e0f5ca1a422d913608fc202870d094208b2119c89b047e2434202870d09421b7c116c1ab0a0a08b41658a30845b02944eb4179880a1efc486814d138a0f94386834f024e05e442d822d0dae1b7c4138297035508b61478429084a192c4138297052606ac4148401140d05e63df814d138a084c1a7838907ca21d4204414d921a226c202870d045a14140a441158f8a1efc2028015004e063c1d08bbb01e60534386889b121a283408a8119128a046c5d5834f04322adc1f08179138a100c47f85530b7e473c36f8b39179a209a0bcc12718fa16f44344115831e1f140a6889b121a283407983a10f7e08cc4e2820f02f20f9408a8a8f068a276c9524179841e03cc1d0818f002a009c0908bab156e0f840ba8178829b05342b885770af22f24578414d81e6063c2148015084e009c7d4811b0ad215b42ab8921176224d44e18b2d1116194c1a7821913da04a45538b49052605341f0914a979b06ac0948297229908ce201823327a92f2e20190d2979323145d88b110cba2f1e2168b44978b2314332866b17872d842168b1c97772eec7dc4bc18932063c5d78f309777063c3e288c509561264250842517762f045b3873b114a2ebc4e389f3032e20ac28b8bb10cd619a47ad891f15e2117476745178932063c5d784ab0942229439d89c713e620ac0cb888d118a108c00e84250aee15cc2f3893b1ebe145c07e8aeb08c23b1a28bc423084a145c4954bc1831e1efc20288c5113624345068bbf164203f44358bc10e8a2d94216857510452f061ae889b031e126442b832b250e09244154bbf8846109c3824bbb8f8a2eec5b381ef0aee2ef653f810316212eee3df840511362a3c07d810310d615ac59041ef83de29e407d892e977324845738ae30f562b3a5dac84915ce1ed456d4b5f802a009c2bb8b5e97674abc0904bb197622e0c3e68b5497631f0c3e28b4c975f223494388a494932ebc5244bab8852109c8678323111528362548027031628340c3490d921a1efc3d98b9296ff4b8c1da49a19342040c4d7484997561f343db8b58851700a400a884905151c2e5bf870b16992dfe3e687cb16fd2ebe5d78b590f662d425d7c7cb0f722e3a5d6c9ed0f9627f25d5cb870f722d325d4cb450f962d925d3c029002a19743358ee69747110c2ae8b30973f100436f8a06973b10a4211826704d22a4c5b487450c5d2e6e21484230e6e18ba5cbc429084618bc3329306972b2dfc5c387a717052e263d88b7e96fb2d344c28a8b170e2acc4e08941071a05d409385a7194d2d9e39c852896bf15a408d4b53802a009c08c8121049615c43f34ad187e64cd255ac4870c2129ae51a8a310f7628b2527ca9322fa2e2a521ca2313da294453f817716a928be55b89c5128a285e0ba820d1fbd25d624c801512e925ce0938972941b16fc1da49eb802a009c08c856b024126fe1ed83f1082d021e043909e935b26b44df8b590f4e2d524dfc7b10f7a2e4a4d6cb8b171e1eac5a845b7936e25e455385b7126925d612080a892cb00a400a8b528db710a421286db218d256e9b6826704d22a0a4a5cae30e1a2b6c32787c115ae2b3c221855d1595248e56189230cc61c3249ec9230e1a198c57e49238cbe197441147318e622c121ebc61d0c42005400e865f0d5602441eb83d906ba043c195492192422e4c3dc8b5492431f143d68b589137226c5c587cb16a9247e00a801d2275247601480150c420a2245bc9b5116d243e1ab92fa921b2e3c3d68b8a9213100c76448ff9136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2adc1f6841504720f1c4c4818b061627f41b086570dde17cc20b8b7314c20fd436589c502ea3fc2185c48f071e1cb41a383b714c20a441ca841707ea27144af817510d23f7c185885b041a1ac409589451642156459c4395866a0d8c4a280fb254a2134089839522a10ede1a3838f07e61b6c2f98b7306c60a4c4a280fb254a2134284915112be0e5609489c5167216ec10142398f4e2adc2478a8f071e0fb43968757084e1094518839514c20fcc36d85f316e60cdc1a1836106c608e418389fd128a2134361829312021e5c8a8859f0252154459c43958f4e28c41658ab684730d0c1b0831504ce27f2020c2b1011a008c3d38adf0f1a26b44888359047209143d38ab70952009c4c4818b082e123c1fa8041138a25141068394848b0d641f883ad082508e63d384a9004e082c11c8245138a061c4c48395156e0fc41d68376872b1d5c1ca81d392be05d41db402385621e344d6808d15c60934158878d0d562e540468ae30c720d644d6802309fe12a425085e90ab62a642ea40238f262c940468ae30c720d64158878d135a2314429842d16d21d143c891d7285a1d141ac801500460074013811b232a44b41d681d28f271e34158808d15c618e43a38791135a0d644574791895612a41f8827c8e630fd49bc463985622e2c0468ae30f1a1aac5ca89ad15260d2c393863906c2195c5bb866116d24bec47488eb229e455465f8a6507e64dac2f9942d070209144a4831701f6263231cca0105622a4c0468ae30f1a18e45008b6904d62e2c393834b135a4bec47591550f260c5231cc731164a0ac45c58a930e4e0d2c3c686ab172a26b4326865f16ee214c149856b0aa61d344a48b3d11d204a4221914f22a21e4431c473185622e2c549872706960234571878d0d562e544d688c5107a2ddc3a688e9229e2114500829310c6197c42987bf08ba1cc431c8363049617cc3658a6490c728045c5834b0e4e1d34475915516d219dc1358575232e2522422c2b10f1a1aac5ca88c50cc219b45b4842d10a520f6158878d0d562e54462864d16d210b432a8b048f7f0ac45c587270526467a3c9c38100e51aae3d787a917150ac63c686ab05621e4c2b487bf0e2220f454988c50aba15cc2bb8b3d160a2524216834916d219943278a010fba2dda388c5690e2120f63d482b10f2615a43df88c5151615742b98577166a2bf44a08bc30692199432789f916de1f7603d8443106d1efe59287a916391e4e3c987a90f562d323c9cb830f6a2d52158c6690cba0ac45b4878d118a12a400a801d09421094582842d164a1efc329866b0ae2155c5aa8b77140202443988b3d0b96168c2218f0e85631974355878d0f560ac45a285690e2215dc32e8a830ae62bd42b48b15002a007401384251272047c08086530cd62d7404889f100f62e8c76c42b18cd21eac3c684a9002a0074250842505621c1c3df8b110ae2155c49a866b165a172c32989ed012204a45a4807b06a6110c149925f1e1e23343c988628f7f1aac3c685690e2215dc2b48a790f7e09ac3ee47bf8ad21574586865d0f7e1f7633589e48f7f24bc0148015003a1094155807b0512024477784430ca62c62383caf10ad22baa158c7ab0d561e344628521085a2bc4329866b15f227843888a750562157457642b184d60d1c14987290eae142c383884505611c4625584a9002a009c2bb873b138e1dcc1f883ad23ae046c45247078bda1c42355c78d011a23145718bb90f5215a456d8ac70b7b19742b98ad307fb10b4561408d918a1014046878d0f5a2ee448687dd0ae615a432e810b960a029e592842d16d102360468b93021610145c58351014e2da439183fd1e5a06c21fec08d1726042c44d840517160d440538b6907fa208c2ad8b3d0e46365c4e483e50256471c38683450cda20a21fecb8b118a10b459292fb11d223d48a78ecb0362365c4e4910915760ff42a98b3c87fb04ac930834d88521094147864b104e0a5c22181ab0a8e167c94e41b18e1a1b0c36f86d70356209c08ac297217d029e1a68405021602345c9870d0c9a209c44d8b8b06a204540d88829068a208c20086df0f46365c2cf85b913922cf41f284430256029a1a6c405021602345c9870d0c9a209c44d8b8b06a204540d88829068a208c46281ab07fa28d42de82b70d561b0c1a646ab908a23d441e914f0c6a1c1c3a645bd884a118422e850520d50ff61a8842507fa0adc953846108ba09845ce870120d50ff61a8884511ea1d3421484270e3e0b2c1ebc88b15750d3635585050e050d1638682930522209c36d81aa8363198438641158216101432f870c821702345c98429084e042c33287370c9e1974500888b16ee2ec41a68293157615742bb83e1167a25240949151107a0adc2b98730821702344628b69021604545d8410b811a2da4462810b16aa04562b98b05085a15a4592410b811a2e4c3298b7716d2231421484270cd619a45008b05085a2c942b887391292222c10e8abb05260f842b88949069e01ec2ab8b3d0252452c4a740d78e7206c2046c429084a1f1408a808d01ae042c4bc8921176243245c8865d16921c4c3b68b450cd62a9c4f68389069a0a4c3348af1179215c449a807b061a29fc0d8c35f022e0ca45d3832a8217035c08a808d118a15a408581b10ae61b6c184855d08021b7c5c88d970f461d543b6859f0aee) (ReplayFast.packedGroup 6 0x43c8b4894c82b7116432e88c508521c4c39c83090a92442a087c00906ca01042f9865d004619ac4e38653102e0e040ad810f22d22db20add1691409043e1a4807b061a035e148829314b10026011808d118a10a42138ae7001229c406b810f159e1f0456d865d0ca60e545698ad7124e0d240ad842d158e1ce4445866b1536277c1c782930e1d056e04680d7021e2b3c3e08adb072a249c0048a71002a009c561856d158e047c080830b0bbe19147e7410f81ae02340048a71198a0234087855d159615a456388c5085a2b4c332894b13be15dc1a3892700f620da087c569158e16f446240d7811a01043868adf0f7a2b3c06b8fac81cf075c7ef40d7811a2b7c3de8acf001229c41a5872d00462b9c2cf85b90b7e2b2c4d4812b01ce2a6c1c780d7124e043c41181ab21aa056a0d5c08d15be0d2c453915503b6056e2b38ac6821f023456f834b01ce2a6c08788ad11e64602087c08d15be04ac386802315ce151c2218ad7275e1b5c1a640e782560234386802315ce10a4213876d111644245c886c30dae06ac41383ef052e217419988c9115a42fc86a8ad30e862b1a06bc08d00462b9c56f87bd159e16e456585bf135204ac2cf800914e20d2c2b58841158d0026011808d15ce10a421380d715be1c843de8acf01ce25a408789c711161d5454d800902b62b2c0d8859f0b7e26a4158895f025608344348927115215ac86a8ac68363023402080d715be1ef45678fad0e19056e213842900460234573810f1116035c56f87210f7a2b3c0738969084a0a7c2af89a905620834493410f811a010406b8adf0e421ef456780e712d21c340118ae7118a1c4c3a3874517962b1c56989a9085a208c27f855b0bd22b2c2cf85750256411c07e892681cf023456f802315ce043c56380e71046156c565815b0e261d145e58ad3135204ac2ba892706ae2aa442088e90b3e453c0d8879c82b72b7c411855b15961c344e38755124619b432a8ad31052209c2f683551336463a073c08d021e039c563410f8846109c08b870481cf023456f870d00462b9c4628429084e10b456987450cc2271c445882915360d1436388f123be039c493810f06ba0cac130923681cf1c343308829068a023456f8355084601ec9d782b51352098447086fb27dd035e04688c501ce035c56d87c1159e15a42ae85770ae62b1c5658927158610b4285812915a61994327894b13be2b5c2a28353052608fc45540d7918a197433480d7075a2b4a073c4270852008c0468ae70e76222c02084a9004e25a40c5815b159e1f0456d866901ce2b0a0adc499002a009c2b4857702362ebc41540e788b202344b48041118a005400e865d072a19ac569892713be0244216807b158e15a4567821b1dd10106011808d084a01040ad8ae705162b3c3e08adb0ca62b5c1ca8927067a093c14f8acb0cd619a448f89df158601ec073433d811a056c020828b159e1f0456d865d15a623141d380d706790eb61fe8ac6874f0234020815b05162b3c3e08adb072a082c18543958cba2b4c4628571158e10b42bc8ac2861729c43e08adb0cba2b4c462892706160cf6563842d0cd22b0a185c65d15a6108c21387390ada14f43358ac301e6277c099c07b02650a2e121815b011a01042b48ac70e561574565820b118a09244b48ac70a1600540138425124e046c07e8fcb0a56228c2b9881d158611740a5415b849a010401184a9084e1284212815b067a0fdc1fa83f10f22102c5ac8abf139a174439d8551152e2d041c793dc82b701041b28411002a009c185815b078e36a45d9804116ce197401188c50cd200ec184415b8482008c020865d286225d41458365095612a40148015004e10941ed873b0cd6194c33489c7123e0a1c3b9832b19fa056c08d89d11452286448b855700f6039c50f428b92ea009c118828b19fa28e45bf816e861701041b28411061625d41d384ab09321af4011823d0952009c67e828b06420eb41e1815b03160e521d3ca230f8228b21cac4ab09321af45b383950f82288c4bc869916c50e565168985163a25045b180fd05be2f02185c04106ca10441d783c71b522d4c5b382350616009c254818b15162acc4c28b1d23922702185c7c112f22ef47dc41eb83d64ad211ecb870f822d62020c0410f7a008c046823d15ce2b3c18585e307690c2e02087bd011a08f45678237011a08f402087bd159e082c12182b1804e12a40c6808d13522a6c3ad89690012074a11ec0410f7a082c25480270472063c12689ad0fce0fdc01d8235086a288c4db8187126a0ea40b78aa70eb60fac63e85b710d2167c6328523239e1b7c5a4829714a108e6126824112f108c61f88359075a1042020c023011a2b7c5c783f700820d646d48411146225d41e18989004e12a41d6818b156e08d44e2825d02ea0c843574041951e023456f8041074e08e2020c08d15be2a3c0208231128a115407d823984822622118c08d048e2b7a0b7c3f723a101060468adf00462e3c1fb84a9004e21342848041128a08c411e89c5030e262463e91d1156d01060118b8f084a01040938129138a0a7c59c4041811a2b7c547820b048205bc4c44023811a1e3415889ad0d562e5401187a715be010412687a704720fc45478029002a009c20a8417075e0ec41b08363146226244fe8283128a04648de42398f4e2a3c3ab84a9004e)) (q (ReplayFast.packedGroup 6 0x14ae54b811716511426380878a89ff2b2c2d18ae687870f0c502447f802a009c4b8811b0331115600a80271509114e2118015084e009c57d853c8827046429e440b88161ed43d78b5088172e245a643fd8e6a2192088c1110e7e14a21f8c73f10c90fae22e8f1687ab0f14520890716bd0f1e3d787c716b10f0e1e185a713290f0e2cf85a3073e27a21dbca130045092e12590ec876310a42139382875b3fac83c8f7f20ee075c4ce82ff1efd0e9e21484250c190e7e2138425027215421c9c357069e2b7a1c8c423084a40d4819845b20610236046800915c5008e004802317250e3e2d28b4086ff09845ce434d87ee1e421a2c5d717690cf639b8b96800f064c0034333806648ea18ac7330d61076e1a481da861b0d5c95642cb86924fda15ac39f072504163db8104856300e4218427d89be191a122c6171ed108fe1e991ca847b0d5c554420d8c4e49220ffc22b126107f626c93f282ef11fc675416f89be114a004c775001105260168acc822b1bd446a411380e249a2087c4c11545041637893c2814700bc0824089898a4dd2020c0371df9002e26781fc8013028c00480410112002c3f389ad053245a41ac841507020d0c19b83f727fe043c4fe8a3114c205dc547410f8f7a290a051c0090112002c4d687e70082028a005c10f0aea0024020802300520054013800b022a253420a81491472044c1f882450762105c54b899102320d8407d820d140a0a0c7d2411380460104004800b022a2534089810f09fe05240e688c50952009c55f818d142e26440ff83f30be605bc19b8059060907fe51c82cb14d1052620a81cd251e0ebc1c88991142e2afa08ac1130012010405180410012044c04482b5082a0c3408a8ab714620b2c53041158012010408982b522d20d6414c83430e42002402084150702043c08984ff0caa197c3a69431047a23a44758703229e4554361814913ea04544ea414992b624b418a8a868017043c08984ff0012010400581ff141a105415a928f0762052411f41ff821e044c04480090082008c5c789cd07ea105420b838106c20d645028a970cbe29dc1358b6c8017043c08984ff0012010401188c5002a009c00589cd07ea123c20a841703fe01640b783592716264408c882a82df00240208415095612a424c8427251e0ec43b98b230d7d002e08980090082002c1fb816f091e0ad4947934d047f26644ce82cb1349002e004811302de010400a802722d210541ac811900160f6a089c27d0012008c044811307ee043c020808d056220b420a841707020d0c1b0835905362a3c11f817700f20ccc53582ed0a02037a199c10f0082231403c8501056f016406e42b18012043c02088c5082a0ac403c850101be037466893e485630224004802302260fdc020841706b22a3c3968425085243245b9808d06c20a6c1498363128a0d0c20a8381091e009c9d5826714d64a3c1d78989156e03ec3ad8455109a14244af89c501765012087c08900120104011808d08521094087811307ee0ac4580841706c20d8c14d894500f608fc9ca8a60847f0224004802302260fdc020841706b22a3c1b18945011a0d8414d8343082a0e041488177056e29ac41f928f22aa08fc4c4430d87ee1db41bf83b114190ac6087827d8f760024011808902260fdc020808d082a105c1c0836306b222844a08a8b22fa460453588eb078e455440a823f81f61152089cb8f0f762e1a087c0890012010401188c5021e0d8414c86570be6105c5c78b7b14d20fd41f887910e420a5c4e68abf0cc20c243a38a9706964ebc158410f81120024020810f04fa193411f89fd13ea1c84211842722d2105415a834306c60d641c089d51226276414b874d11d223ac0899155132a11540ed8bcb01e62794185c7130a7908fe1ea823f128a0d4c8b48415056a0d641c08a61151e05dc0518a30847f005400e809109420c2c17c8505047e0372185c3550e4245a420a835907020ad451e891b0e9a45f44758a0922aa0f1c22a80fb12b90ad68b4833707ee4ffa13ec10f011200240208023171e2814390835504fa2a5c15a8a690be610541b18381129a1d348be88eb147245541e3845501f6264215ac0230112214c5028b8f0e4200240208291056a0d8c20b835507ea0fc44e68abf0abe2d04363812b24c223d215aca0505220ad213ec009008212ac25482450e8a09f2087c0890012010401188c5021e2e3c1848853140a1c8414585f314d20a442b582b5a3d22532158c56b12990a2e5b68b8f140a0d8c1ac894d152e243c03d826b11e219dc8ef86db284a29a2087c015003a0024020916906c60244462803b0a0a037ca1894188113043c2b980888357256c4f889d904da2742044c10f0ad2002401188c503561c44044830916522a5c332864f0aba15dc5028b7b168225341a387dc835700241b281aa847f052405f423d94aa27c4513815b1505043e00483650082008c0879169047906c65e38b10821f00240208023095200542508027021e06c4188896f16b202242bc856d129a1584594811f0202172c7d585dd1fa506c60048365036219a411f410f80120d940208459021e45a411fc65d0012010401188c5095612a41848a970e72091413e41b1801206ae0209168821f116400483650082197401188c5021e15c48b4830882b70d1c0bb410f80120d94020802302b6) (ReplayFast.packedGroup 6 0x172c0c58d9f0be6275c3778414876304ac1b4873f084e108c29e8369002a007404882c52546009c08c83a78796227a1d0c079073204ac1b4873f029a04942548423084e0074250853d0aa615ac07988db1fc20e9c32b8351049a22bc39885e886a30ec41a88b8f128a2ce45b983930252110c2f6814f1026453c76586330f1e151a1a8c72306a21ecc3a68b41074225321d8cadf1596249c094835713de243a1d3c01d06d204ac211873f084e14f446d8125095612840e986eb0efa09342f9439982560da4092839916c90e864798129144a053a1cccb6d0e7e12a42118427003a12843d987b10f5e2b4c5a28b610e0a09342f4853d11b62a649bc438f87322d641c789cc87330e644db85a313650e662d385ad16590e5e5b68b310b5a26ea18acb59129a0c544e6412b824a04ac01142c3885a2c32095c2c30256049418486b1029a1ecc3d885c5036214141268703071b330c20a4369824a008a161c12500460534095812506121ac424c80150f6617143d881b10a0a093420a83cb079202a437d8c6a83a719ec1d3867082571ac40a6812506121ebc5e1412586d204ac09281d3011a0b0c1fb88ae86d304940e987e6862b0d5c8f042c3811a0d8433d42318462117422d8f1884633c4423090a883a704ac09284ab0932108c2138761049608c40e9873f1b321e1c322853c83a7074c0958125029a2f0c3e486b084630e340e9c1d30461092e21484270c2d08c609583f10d61074e3b0812b024a05341f88bc30b8a0fdc3e381b123ce074a0edc82b0741074e125858082570e1409281d303b604ac046408b81164a0a095c24d00122e2c20a8009049a0fdc18884ab09320e0410786bd0462442c5e5812b139108c621193ef260e0b0c20b412b869612ac214859f0b722cf40958a771082098459287430eed083e004824d07ee4a3c1d78435091e26345068abb1292285c9a689c883b704943f341d380122a4c04683f7024a0d6445787e6824b12ac24c84a1041e0fdc0048125070a2e2c0ed8a9306b208c41d8916908222aec3aa820b046a09041c089f31392074c4c641db87ee10d40048385129210a42138727230223ac8aa831511161d0c59289050702076a18ac3110076002451a85c110aa45f45004125841e00241fb8435007605342558499062a1afc51a894917162da41ab890f085a1c8c4758b2522aa0d9c549826d024a498c1c0889f13190d9e01d8009146a0fdc24c801506b24a443a38411015233f41908528862b083c1fb84350076053443283f10e3e1d0435889cf0d920c5421686ab0d32289c8c0835702020e2c4d1431594f22c5450e826d071629da107c14d06d2141404691d310ca0fc41c290df0e3e1d040bc86b10b8a0d441f28397062a29e458a8a4b06ce25c41078399143a1ab438186c30dae2c6414b8ccc8733276c5744367847e279c50e4315829a0e5c1a887410e3e10b434c874d14ee293447582610d5645541248315062e0e84079823f06ce06aa1cbc7410e0e10b453c839707321b2c50e47078d320e5c1cc8a270d9708fc1d046c9954210b455543a192e210b44be436986d20e140464369871a0534569842d06d22b1a1c6c14d113621941f8873d175210b458887cb16410da61f8808c829b0da40a6838d07421b1e1fe808c874305341b48ac315e21f2c580438d95862bc43dc8b0886d30534363836907ee10d4432873f0e6a16121b4c6c7029a2bc42148029084e2c241b487b1160219ac1b2865d0e6a194c38e8767071a0f148e5897e871b2a7c57a89e1093200a400a8a75051209ac1c683cb0792330c50c80a919f90e3657c8b090052005400e8027113e3e84a148a4725120e34365904886d32c240a68af10f6a2bf214cc0a918d505360a68afd06d22c0414c87af16110a660a68afd07420da458087c91586093414c436986d22c2400483fd16090da61d0865915f20da40a68afd00122c142bb892b0cca15743db8af515da2b0c094824d0dba0f5420b8a4714ea0f7c14b8d9d197d0e861d086c780122c121d0c3a11602053457e85d70956005425080270aee24ac2b4870707fa2c243db8ac3049a0d941ea85f314ea047c3758a4702021b247de43a1829a1d2c33d814d15fa00243d78b0516120e1639e8864829b05344f0838516020d542828009160a1b1c57a87230e9a23c48ef83a10d5a1c0c33b86d716121ecc56183c900e50e8658089e115ea2864a108a470db619da1c2c9e10a0a175c00a801d0aee19742ae87070012024457a8aed0e5e2c142858705158600245828429084e1cd438e8767153e0e843568cc314320e1482e43a180122c1421484270e6a1c743aa865d15ea1c0c361865307411c162828499002a093420a80df07961bbe1e480a8829b05343358b00829b195c2828009160a1b1c57a814d1586093420a86ef19861c0a0a6c72300122c14155814d06a21ecc3a68b0911d223ac8e98865229e45545238741052e29d485f8ae90d86286435687028d8f141424c873d0d5216dc4328b090f662b0c126827518d64a1c20a46b196422c042168b648d5724ac21689388d331cf43a08a828c8f0f3c8e54645945627aa31cc4431e15185e3a0871c8c1b0e5c50845bd8ec24d5a2ddcadf15a64d9453843e787ce0f8455f45b78852108c354862e8abf045c29445458e162b3c56f87c715b50d161a28849159d))) (q (q (ReplayFast.packedGroup 6 0x271c3b38755041612a424c8027024a199416282bf03160d1411a92a325e22df40ed86bb0efe0bba0edc3fb075906060b48100829704441fe80a6824b0444053873502020904121814b0cba04920a5c101048608a411d82410222029c39a814d0952005400e84a1084a052c04888650ba20e1c1c7855702a706c41a885c48297044439a866b024b21941a240a7811a12a40138101048208d40c3824d048e04440a684290846109c00e84a1084a0024011898d16aa27241fb80a70e76222c55d8175024a155c36a8b3d0b9a16941c341258012263424c8015004e046c5d786ae814f26340888429002a109c013811915262d9c0538b251116472455d410182220e840a5815302221b1c0888101030219ac32981248303102c0884125820200a40a58357002a0a1c0a681110e6a0c5421484270cea1c743b381250b8a076c1f382330aba17a42cf83e3162a27941348390824b044439a810102960d5c0a6855f035600a400a8287072104060a58357062a04440a68015003a199432e864f012204941fe83450ad21d4c1a2855d020104966618124820312a425083450bd217540c0859f002a009c3c58395023e07140f981f906820a3c1a3892715962b1c53889df142a04a4080873304ce01ec8f6434787ce0d1c3db89f9166a2dbc4a0835306d90d1e5bd8a97129a2d04502834706d90d5e08883d3082a0da41ab86b30f150da61e98569169e1d848e5834486af0f4c20a81110e6a219411f838c862b052c088814d0ae20c541ab857707421acc3568153036217143e68bc2814f04440a687350e6e029a1abc369062a04440a584ab0932054c1ab4387870e116c2308f0e870f0fac8534369822215c40a5808d0e6a15dc43281db0cba0d1218ac14b06d20e1c1d9839906290ece088857100120534214842710de1c7419e8735014d0e663638110870f0294635436982221c4c18a886507310c5608885770ae2052c01181db0cba049420a834483b7008c0a6830903621ee40a985c48297052c08883b30e6a0c540a684a908520054213801d004e1c74432876703160e1c09281db082219ac15b80910ae215dc1b44125824a2e6a208c11103b6102e1a285690719076e0888735029a126400a8027079202a41df812103b50e360a685c517861edc184438787661e2c0a5c11107661cd418a814d085200a400a8427084a1c74661838d02961d9c33586a90d5a0a241c381ab211e116c820414b82220ecc39a8315029a12a42148015084e009c212871d10ca330c3b3818b071a0d142bb856902320f940a581ef08b63f2a1f2c98512d21edc4c843c789561264250882b13e6069a1dfc423002a109c013857108250ece1d08110862b044418a83a180460e664b7808c862b044418a82b7072b330c82288b70a86037a1b4c39503620d463dc8308862b0c541a8843d01b50d46088835106d2229445b801d1fc10da608884ab0932330c1abc6bf0cba1af21a8c11106ae330c1a84357803a22944da8fe0862b005424c80a90222007418a8091136a06941a8c3c101190c5624c811102ca2eba0a5ca0f211d049602c849918d6037494382e7058a0c52088c111024a10a42118015003a1284011873d02961df41d8824d06a21b741b088af082a0fd41e583c9198602fc46e82c50c5d0d46092814b02220ec43be824d0046105439e8429084600a400a83c9078a330c899414b82220494011873d09321aa42db866102961e2c0958a4906a24a1c00a801d18d6359c9db4351847e0c561e8930683a726444c487b312d1052e088812500461cf435486610b6e1414524812b8f1649741e29306822304942548423084e009c212812b0222052c06480d300461cfc29e816503a614145248583082a123c1d983cb280a366a0e9c4990942074a0a5c1110256049424c84a10296074e28381d3049a1df20e9c423002a109c01380230efa1cfc20a853d0ad60f2c3c4414b8a0a108c00a8427003a1284380802314921cfc284925d0a7a0f2c1e2944108aa114c06a85f3117104460928111149204ac21183690e7e109c29e80f3084a05342b5855302220e64092877d0296005424c81d304860da4095812502221df41d084230e7e109c29e89eb0c8e02a400e84a10cee1b6c93580d883a70494088877d0256108c1b4873f084e14f40a683a10ad6154c1cc81d3002a037c06e80590d5a4ae42a1811703560e420e9c77d01e610940a5c65706a21184997411187420da409284ab0942044412687050cf6074c36e86ea82230e841b4812b02960444123828b802a037c06e938d0829052e0a683a1073204ac1b4873f024a108c0148015084e14f407983b102962514145867713fa1b6c03d835314c20a441df8a8f0c8e0a1c951428b893200541b08657078e4a243818cc30d5a105444f80a910ce03620a5c3b101e60a2c3d88935121e23a48a7814b06c2195c1e38b49197e29420a5c90f11e6289447891df06ae19dc4f686db00f629440a582912842082c1df8a23082a0f0453f428b876203cc4a68357121e23a44798a2507ca2814145807b02960c541058a9887cb25341b0865716f60f1c9448a690e06297c66189cd07ea26e21e3c015004e17cc0ef824102310ec62058b8f078e2e1a1d0c125074229241d0836902561cfc21484270e3a1d9c09284a909320054250802707621564088824706c6) (ReplayFast.packedGroup 6 0x12a425085cb02022a9c5678b2d126a27b41f6807b069e04a40a7881322a20a441498a510db62d22080c4250f72277c4938acb09fe01ec787865308862b5a06bc153029902e63c5808f80e6023c280850502221cd4052856910ca330c06b835f06ca0e3435980b881af01cc0478cc30bce1054039808f0a020444661873510ca15a40528505071a1acc31093670173040c82e408f80e6128479a40738202023c03980b901ad02963b380a481730e9c092812100e6023c0808499002a009c1d883450e6a02e44e3856d0af202a408d83c7132225e43da8984824b04043348101024201cc0478a49091a0a2a090c073011e040424c8015024a02a4090856102821ab41d84141820204940908563002a126405480730282023c03981210202158411a8a48828349741274121820201cc047814102420e3a0a0c0730952023c25085cb20f50496039808f02020494123857914910496039808f020212a401480150942009c09085d1030e093c09283b10cde198c2b6856102360e3c520828920aa0cbc0d583c903310496080812500e6023c090824f00520054336865f276e03643568867050e077c0d59036824308d406bc3450cd22922039c073020215cc06b83cf0ace15d40478015004e04844fb811b048608fc05c877c824301cc080857301ae069404784ab09420cdc19a83590efa197c356865500b2251c62c40d78202023c03980d7028204840138575002a159c08d8a410ef904860138575002a159c08d8a41093202a43a084a9005215cc32f81d3024219b40a58287065a0ee40c5882b046e05e40d887b3128a2adc518818116c906c655f894d14722db40c0c17501fa09a47cb414180e6009c06b81010aea00542b3811b14821264054808f00522b9c4938ac70ae60e4c3be855b159604a40a0865f0cda0a1a0a0ca4115be25a43a084a9004e0cb41dc818b108216b441582371351035e0478101048615cc03987410abe12a4250855b0bd217540ff81210efa167c1e8878b0aea1234336865512ca037495080bb068641740a580d7202e101c56f892715961c948cf81411081052e50289fd0f66277a039c1010aea023c25480150942009c0398243024a159c2ad811f0bd217540a58cc3056d052e0e281f701b901ce0808575011e01cc0a5857303a5052e0a5810082f327144d487b31399052e2b389eb030104865948b210f662b1a052c735138d01ce12680b9014a330c03940b987921052052c24d0932005414c408f82020294047878b091a02e2081c3831536183453640b98932005402c93b701ba06f405440a5811e1d84125810108b200a400a80a50cda195432f866905120bc43b0824b029612a400782d307020ef408190df024216ec05c8a8f0f9629fa090cbad13bd02e62dd8ba9017209ac53b8b7282070e043b089c70e3e0fc41258179020625844be896901722552081c7750ec2092c37883f10702271c38f8179039612a4013818b002a048401482890362040c4d041cb94f22b1c58a80b913c9040e081846714d906c67dd86a31f5d05e658c8a87155e2dcc56b89bd13020d2c1f0820882970f4c91a40f1869233d2052c08f0ec2029439a8782814b0404246808f00b20b4c06c80a524ba0404047805901b20adc3b0824b08b21dd424c85450396159c12489eb03de1e2c94390371f762b747db408f820212ac24c814b0cb6023c333866d0cde1aec1f880f10aea06c2078c761138e1c7c25584a11986092c00a8027023e05e4078833506860d843cf91b90a8a1ba42df8a0d0bc61bb40e58a2f0e9a23cc51281db163a250454582951381076e3e4827b20b9072e4c289890f9225a2078c0f105d60af40138015023e12a406f80d90396444423f40f1895612841648dbf01e1072e10584a9004e098415e911103d206644a8890b12e625820a5c3f1020212a4250814b0af2158c2ba81b10df6294c48485cc836315141fb843482970e140a580270ec2092c00a811f035605e4197818183de3ee20bcc6ad07a6029447b81cb048216f42a2414b8ec2092c48e9036824b1234080c14b02221cd4080814d084a271c3b381810362178c2bb8569046e15741c381250cba05e418483970b5a0b0a092c027084a05340928015022215a408d81010bc60e1c12682370952062c25584a1071a0f9432786650dca076c5c3894113f21e3c11441db884a1994327855d0ea615a40fc832b0a2e18840ed8231129a2814379822980f63c820fcc1ef03b625345028b4115ce2dec5948a97069e1f720edc78f0f6e3e8c4d48175153506c6254802702221cd44e38767084a05340c0812503161d54080820b0956108c00a84a103b60e1c0fc83451092091c11a838f0aae046c5208b7d045207bc1178aa703622d644db864f0f1e05d476a86e51a9108be2768fce8453274c11c85a7132107e60a68425070e049408081110cd6197432981f9046a0e3c2ab81790612169c0d841f983f2093c2b2838e83f3082c117839f03f224d45968aa7169227b45ac807b06a604a44a783ed0526452a0fcc4250bb20f0c27f87b9129a2d045bd807b0c71076e088814d095212844b585d10aae08d41a2865d02a5060608081110952005400e84a103020244335866503f20d140ed82350ba107e60888569049a0e320edc111002a00740c080910cd612ac25086590dca040406380cd0e6a)) (q (ReplayFast.packedGroup 6 0x1849f48c8720fe024c1184083a0fa40dc37c90630982116c041414b829603047c041cb81d2441c0e5422f82864d1a0a5c14b202e3be4049845f20fa08bc159889725924afc83f9063046336ec83d422f80ba117c7e38fb92286418a0a5c14b202d08a603092c90dea224c8df90db026644d20a5c45b045240dc123806127d641ec123814b20f908a681b845b048e01849f5822f04624c448ed8ef9045208d43f687eb042a214486d88830d2e2b9499c92588463225411c885125ae3c7a117c45b048e01849f580f3045e4c448ed8ef9046a08541188ae50c0e42e211ac8590c0e41f2118c215046208d4199424789d608fe02c8f80847700448b142398066017422d84c1112a224c44b885111060acc92c843123e64ba47e38609263908d634b87ea846718ec9d24111a7623fb2005c00b1e9a3b14831400ba02e002c0888f4d0d121bec060845b1f0201849f5907b09c63dcc449935c845f116c03093eb007e130444a889310a2436c4418431085e017c9118609208d04460058f4d202e0444119803f1df208bc7dc42339de23ecc019822f8286177c8a04111845e405c81b8b3f1df21bec34486c326ba094c22d8895022221447b6941c8017002c83f8f4d0dee4c4444990db018244947c04231839a073c8c4900a8017002c117c033007e3baa005d017001608b637b907e80174c4444b82b308b6002c77c822980ba3f1c7dc400ba06e3be4079845b0982129c3009311112e0acc4498883219a1cbc20e805d24e647cc199907f04c604a40059046841f073417c8b168413074c2ce41ff8906019402384e7012a2cdc0b2853926fe236c7f0849d057e1984328866516ea16041a093f10275002600486a483f3002441741ef801231da0f4c00926b504ee004813a825b002409641df801243f20edc0091675074e00487628397002486041c5801212ca015c0090055045608a82f9260906c6241862a8357010c99f41a5937e0f720ccc2e924a1064e42882b0831713ac0c0c0db00ca2ac20bcc2d5163505d6030810082a7245477a414f88b6053434082dd00c2130420e9311237e225444982fb05721254441869d0d3e47dc91185fd0c0642fc3bc8510829b449440492c88297116c26092d70c0e00fc63186f1094d05064609046826f00c444a8893112e21441598431085e020413188c08267469c14b845f24e645cc1a984f6825f130422f841d11c6469c25390cd24e6225444988970bda180c496849511060acc46388cb0a1a47cc19988bd115a04a42c4412b8982117c25390cd2622469c93985ed0e5e225c14982b311660d4c199400b9182002c994412780ba130422f841d11c649cc2538895055617ec8bd4125894e22ec86641218df24c6a088c03100ba117c20e88951126225c33988510fa6220c159874f086210bc28792e701021e1c30487551939042e218869710f1040e02b84c7006249d48b984f3237e0ab4157889511260ae442390db0162049c1f787d904a60b6434082d10d3e1a743ad87290bfe22f420f87d30a261252080c2ff089a2c6a07fc7bd1ae9029e2c280a70b05035e02b84c71126225c86d82b3016602c49018fc905fa0bec0938ab881731d1c1ad832a8153025c2cd8a02814f1d0c51040a5a5b249e48e281770ca215649f340918df213d2047c00901d201248288187220e081c67d812f026e3ea413b8118811b33ec7ca820680e7002415082a7005501be0048a4527c61e82036c20300d900a680b81931fd9009e2e18a4480470f34452401d805a2caa004c8c5003a002404640158982476c8b68448801f00cc0374009801201cc013801d002a2e2c007856d003a12642508507014d003e00e80270e720d341b28073095212844e380230ada105c1db876d001e029c8da824106ce0f6a00ac01d00e62d5401385210e96044404786f10a0619b42b78a011292197c5b480ff11d223ac479914f22aa289432a8b77052618dc49684cb002a4a445df898d0aaa03cc10d830d1679005600e8a0116d21c8c1aa874b02221164014801515260a241358319007a4334827408f8e9602a4039c0270ad2159c0884027880a007404783f70122009c039824d014a22bc20a8009146a0d641b0829b0702293a054c01d0fcd01ce013801d01221f9a013c01d011e002459283f7095210a4213802712de0c3c21a8241046a01cc4a4898d030e272407e8f9f0e9e05d41eb4091811e0074254800f0012024432e866902150246004801d095612640888b8b0cda195432f86bf18b21b7c04840a5841e1052048ca01164a299451a837f2339023e00e802280e700540138958803b01cc00e84870221007600e80910cba19ac0398487029a1cd40478499002a142492e812b07960f1405483bf19fa08b2048c073011e1cd400e8465090e029425484990942009c283878b24ba09d42f383d5067a062c208401d8e6a023c23280a5011e01cc2558015003a128421280b9068a14042bb85690aba05341c6864f0cca2e6c372809104c2040406b89df124e2b6c5658ad700f61b1478940d78f6e0f9c4a08b3516de035c4fc410195ce2d044a68a0516f60f9c06bc07b069e04a414988ed0d8102e605c80a5011e01cc24c8015003a140c282866b0cba053406b85210ae2155c5b3809101e604045ac8ae716da2534502821d02661f942958647064202a467e8a388203) (q (ReplayFast.packedGroup 6 0x4d3a009c01300aa0b5c22d921b0fee21f4158860905661fcc44192070982106446f841d0bb23be402e84b123e64ba415782570252050202ac01300aa0b5c9a740558026048480b845b001613042ef825d0831004e09b801320fe015481b40e585823ee202ac055006e3be437b845f0016130412e931a80ab40dc8318111202e3b3483e8483006e130420e82e3235219fc37a893f0ff61fcc3fb87f510be1d64469880f112a161c90292670bf617fc302907b26fe04347dc819d01ca0424083805500c204fc4ab8f81058e0afc0fd81148223418c766907d018e23bc7c04109a3fa481490787590bfe181408680e502110436286904a815b2d2c98c40658df24dba009d063026e02b4032801281ef1f0c113401389023e0483e86890df64b0425d861f27260254273801280cb002c26080f70222048480b90371f0241ec01b85df008e0194014810c8243031c7c0411181ee13047c080c703fe405c2ed90371f7200dc0ce810d8df24c2a07bc4c1206e3be401b82e308be0482009c1d308762dac0098232815b04dc07b90631d9a41f481b82e3006e46a43f984c11d9a41f4086907b0df207042eb85df015a05a480b410d8df217640e040ada1b644d40e684e300c202cc17c804715de044409e879b0f3214c40868b6b0c464ad4056413d890a49949fc813c815b18ec2fc8a7d003602b209ec485008e499421c85850c9e500209bc00b1e9904ce77b844a8223018486d88830166083c89a410d8936164c31189fa82172dac96040f789d6002c05580d881070b8c81b40818bb24192005c0f7010604340408099001606bc7d8907c81ef020404c800b019a11644c9813c81070264005869309d6020c02c8f81019a020c040842b04c23be408881328107020c83140f581ea1f4a041c0811326116404140818132002c066808108be3be2041d2cf010305d404c800b02da020481b86f90205020607b810d035e0184040891905a63b1481d8101210902060b680f720fe418c81b810b0066020c7dc80610982107409b84f30d2e1fac0408269020103de07b8ec520f903de83e816d0d86018408680830982107425f81db20f6418c81b8fb9006604dc4e584f124b210c40dc93df01ee05163f5833282671be40994127a87a3e12086c099001603347f68145024e04349679036821b0574260841d1df20174086814e828b41f47628127a0c602640058229024e1a4c27580591f02053413086f9026605b2093d07d045205b40ae80c31fda3e04175804b0066038c09386f1097e017420e81ab20f608d483f8697224a1ffc3f5887910020514040925908621f4c2928256846b1a24631914684533fb40b6814f02ba40dc0d580e300ba107409b931123b61bc40dc88790d2e41ec631907e837300cc02e841d24b210c488e81528357038c019814b1396075c92c80fd0d3505760418fb882a72004442889526824c420a5c06102a504be2c381c48107026400580cd010604bc22d845f035611647e1813c81073be404c800b0452020c37d8b7902ba05d411a814b23b6176483d414b809206e495c8161029508d60198b3f01061bec34484bf00c2026400581b90126138c0708c631ee6496421887eb0a4217ec90e941d027e45bc08e4229825e41f20d5d1431e110576097815d2086418a0bac0990016053e0618f808297225442892590ce614848c2412f8132002c06680832286418c77c86c30df204ba09ec45b08be3c1a070c4e30451020e04c800b019a04f404180e11e3d04f604c800b010604f40668f20827b020c8a18099001604f422d80cd1e0d04f634984eb029a04f402c80c71e0d04f60668ed28107020c8a1813d20fd04ce019805d08be130427991bf094e4334099889327be4e1a09ec0990016030c7c08111827a418a041c08320f903860248099001606e40618fb125720b4c0418eff1dd605d476840839d8a01740248099001606e495c82d31f62030c83f80831ef6040481840838132002c0b0804903724ae47d88083206e017422f80330102058437b803300ba117c260841d2622129c866889704c6148408d80e10fa9020e22f84c10fda1fac15988511106225c92c91f323b6148429f85d72575017e2729376802b0ba4959400b8016020c7a69017035608d4967801508b6418a00ac239058a1b0c08890631f721be401e806127d613048df84f3219a129c17d889327be17f486d8883002a18d402f90ff2445044637c9063098213cc0a7889320ba436c0a58110825f00cc0974239815613ac06e4235a59e08c40d541579582055a118d06303e31a4c12341aba02e06ac96781f08453165434881c483e32de436182610bbe018484f845b27d642e49109387002a225444981cd039e214486d900915ee165c14b91871faa00f4906939b086106ae0d58b791f2506ae9678b791139020e04190171f0241fc89290db112602220a5c1b305ce06aa041c00b1e9a020c96786930501020e041814a82bb12fc25e909e82974b3c8314083a02e177c0608261202e020c77c411589ca045209ec45b03e200cc114410b807e116c08584c108b600fc25340ed880e4172041c05d08be130401991db002a450444a889302862144441925908621a14223406580ca13ac0fb80ed132d002e00580831e9903b6181830102ae057453e854f01da04f2041d017029641f404190370df2) (ReplayFast.packedGroup 6 0x1e9c746429b9cae1f147464299892e4f2214bc7c91d010a56246940884630df4118429389464f32147c0991e0104d6393813484cf004413342278f82089a107c7c3041d056e1d2815a83f71a440fd417389c205ca145c4cf0da50a162618590828f013c40541138bc6044a09ac147026904f63498cfc81eb134c5a1407f80fe04f48364017858a011400b802101ea0a22140c2bd04f7196400e42778a663d9a13ac7c71cb109ce0228a0b226e036a134c0930389045608a920084cf147409dc13b0aa104f637d8689027a188426f86412236007415e8fbe83572b440d542658f021d22131c06b08ee44da12ec25d1f1a408c0e78ffa84bb03947ba81d11ee108e675382391d5108d63e0823484af28fc3d587bd1b1d093e83d85d920e9092e80b85db20f5091e7558ea90f5a398211cc7a71d5508d63e387cd1ce908ce74887c71d1908c6482929b06ed08a66bc82291d5a1f2473242298f861f043dd8e62844f1f343da8e78841f1ea43e08e66840b28fc8b08d7e83ff100c03741fb8b2a44820f8c53b0239078e0fa8302837334047ec8ead0f5a398a0d8d0e706ea05d20d5cda7060a1baa0d1c40307fe1baa0ccc73f227d061e9878186832f4ea48878ea70f6639820c5c18b07360ad4708838b1c5904169de857b221a04143dd8e76831710149df839a827b04f4099417f89be1a2437d8641279905d6482929b06f105ce038939f0ab6115a03ac075003905360b98d68827b1bec0bf814d027a024c25f826509be1a24583864102ea0a8c00e417f827a024c25f8265029a01c40bac4df0c82368422b876b0a35053637d814c829f01240d992b8829b04f426f8689012612fc1328597279d04f60a6814f027905360a6911b01b105ce6c087ad1b0505b60388f6501bd05ae3e28d6a82ab07540d080f2829f40dc0a68ef902aa04cc0a7816b27a6418a0b5cb0705f205aa0a7c14f1f0105ae54e8c4d06610556099814d1d9e00c40a78f2900ae2c1c37d93d305f23d5c90c84611002200c42882b308624f6c90141538a7e16ba0a7d11b026505368718132829311dc56441418086008a09ec07f214904de9168fe8826701fc83640a1806e02841398521146d044617786b8821f013c19081bb02aa4362084c7b319d103d649d85a910ad03ce2ee909881cf1d3c2c040e583aa039a04dc2e900ca00949d340918ea21c7203fc00b20e901569d18fb080571c6c1854023812e03a4015401da7a21ba200ac1d30f0d004e0198f590861002e01180130016189c00e8fb90df2005200ec01d20f9005609b8091005a017422f80130016014c260841d24e22394279931b0556225444b82d3050e0acc128801480470534005401d80264e5c005401581ea01fa005c0150122418c09b800b08be004c130907d269e05240be81928017002c349822d0221002e09b8693022204f437884ef031e117c030801300161a2401180f3009e48fc1698b85003a3dcc15587eb10f22772011c4ef282e1a2437884ef031e117c1748b8523161ae400e82ab050a039200ad06303e20244011801509d6049c09b801304c20444378813d20ba3e040d181a103363ee480b8fed163e462c1698109130d008e09b810f0df2008a00ad06303e2418c02a818f002a04dc00984eb08b600e404d812705d243ac44087f111fa3be2090c1611e6d026e02a818f026e004c275812705d2024408886f1027a1ae48c58fb91f0206740cb9017050a07840f183710519024600a8ef880ab418c011c0151df204dc4d5801304c2042200ac01300464e040488013058a008c00a813700aa057c0a9818f01364d3c831409b85a60b94297905c8123004c0119381029d019619081bb2401015600980230016062a011c013026e015401184851f72065c0d1819d20ba405c1628169028208ec97240238982015424280130c4e4994162812100c204dc7dc803501361fcc44181330fea22547e681cd00ca005401185d7012104860908065a02e130409b801500ca258a011c2c502d224ec2c1903f1416008c45283c1154904ce29f855702650576039864a80ab418c0ae801500aa04da0aec15d02a6002c092889082bb07c400a4153826e053c277906280cb1fd444a8064829f08c400a414da702004a07cc5310871005683e814d02a603e40a79063002618841628015026e41740d0901705b6031c9a78f8082a7054c09b8fb9034606740cb901700260b14310905d05d22b54972814082a7004c0d880f9029f418c09b86f7021d03e607c907d029b06c40094141858a01142468169127647fc034840d063605aa07cc0f920c504960638f8a81f341f409b803908b6004c162804504c2130420e862102820184277934f031e0b4c56a828704a203e486d88830fa22bdc89a91f705f20a5c0e681730c620494378918b170a061c9708ff081f304dc9a784ef00c200e422d8013083a21e444992570562476c0a987d305b603e482e80151f71050683f814120ba053422d813709820b6c2ef84188283004c16286210df60ba45398199002a462c1e882850282053609090168283116c09b84c10416177c01482051f7104f6310801282571e64091411580224892088c03300260984095410d82fe44d2084c45b09821fcc3fb8883056621f492a898f25d2495c158829306a617b439788b2820f4b7c3744013826e004c81b405585be))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec83f8f4d001641b4270802d012a13ac23592c3273e18f488c810b16d607142cd82c1049e0772054d07f206e010483e800b1b1a41b2020c4c5008e3d34005906d09c213ac37a867f008246a417184590ff61fd40b48153273e236444a82f90bf618c488c925b02da28ec9bf86cd20f63fb40e68fb90b421fa2023c0d91f02011c08084eb00fe41f437c907b001641b402684bd01260b340e4853f01f2185457087130152161c7f681d708890406005810120d9011e06c804720fa002c9ec906c808f002c83680d9097a011c1069036808f41fc0238f8081b313ac06c42678e1241f2131cfed0052405c0e7929881672044059424184ce425a0f6cef32099077626286f7261505a63fd87f511b22254367828b2591054e41c898682672cfc82e408981121bdc0184125839a0ab201bc76f006d03e623480f88033137400c410188d2491c46b84bd01262ccc07093b8808f015c16c810080332e342a6859700321754884818c806f1dc40e24021826600dc023802104c6033632b866112a6125c5794037818e418c066803681031dec83e4037824a00dc040848d004201fc378816900163d248948f4f1e4e3d4c3ed82ff02a505a60b4802100fe00e40ee9129049e40dc7c086f11b0d0776157800b038341cc30d9032810300dc0928f4b02d2020481a4169891a0ba40e0412583ba3d34005816900421bc4836806b2252093c092893b206d049601c82d7024907767a581dd1efe417403f939120f107760b481ed20ea00843788f4d007207740228241001641c46818f7c83db41d422d80210e06438c83641dd80720b849138f8083830b14310827282a717640a9413da1c63d6a010c0211d9a00da010c133006e44a40104127a7224172040cf7f00fe186c83c4037a0fa41d40408037054605a40238240806f033409980c720ea44a41278f4d0df240dc1718037024b07047c04081819a41d40409067024e049400581dd20e1049681d800b20e23d4401c91292102176487183fb1b0d0206040907502d2011412082a2810304f47a39031006e4eec83a86f9024a070400580812252418209ed07503da3d04303800b1e9244a48718f4f1ea6176409e880c83db016483a800b03da3df47bb90e31bf63e1a0f6c0390df207b416f81c083db002c2ec81ed225241b20a9c15309e90abe0058f8e855b131c7e642a7858a40fa0f8c32303e1066e844819b1ff10a662ed8f8105323be20a4c06b0291035e06b8f80853307548ba4295a1c641fa145c4590c624e7a133cf89210e3fdc126d23d0fe6269a124c033095d02c607280b084870114120c2c518fd021e0438986847b16142c18515027508de0058f5a845b1ba40d1913c841f009413341ed801641bc87190831bf640e40eec045058a098a0ecc2df24950746871908282171a2c346810a837b083c4d88e6481fb03f483d41a989a643c207ec0fd20e905e60ea92d11fca03ca0b9c5f307e628ca0afd3f50f3a1dac0e241539132224c46c888f051503f6010807f0bd203f42ec907f0f1e3aac0af87a31976148c3ce8a5307be100c71f87551d5208a469c8389202e0744109836f0016305c43485650ae222a474f8a8d1d2d03f603f822c80631384038878f09861764449803124da223c17c8631147647ec22b409b82aa06844194021a0f6008483a403189c201c437b85d9099e1e3c44c889324da2364447863115b2115c2498152804305e404d81970dee1764267878f004201fc018817308c2077444a885124b210c42fd80fd0f464fd4529929d03da507435c8a3b05a6002c01f8f4881fb082c7558e8f0aea15cc2ad8243185a3afc7518ce901fa08f48d5830c82e700840cb878f0bb21bdc03f81730f464a740f68a3b001641820b9ceab099e002c27a906124da18c40b9409b81361d74010409b8136065c3c784cf0bb21bdc0d4817982f200820d4c02d09ea4c2c44a88990fea22c404e905d07520e743e7409ba06e418c0cb8021013605e60638ef881370ba401c86f70bb2133c3c7807f08c2077425390cd2616226444b85fb0e5e063c46c82b3170a299c8028eab1d1e156c9358ea305f2142c31686d0807f118420c4021a0ea01fc010803f02f242ec37b824f20ca40e47c184c509ea225c0668efb08c2026a0bccf81004200fc0cb90370dee130c2ec84f5112a224c423888f23ea06a40bc905c83531e3c37b85d9097e0264105807f07020bb40de88191d5633a41248237049a30b46a28e7303b20d3c2048873104a06a20afceab0a46398201fc02100fe057c12090bb20723e4401f86f7049e361c7a742419f0209040af803f032e1bdc2ec8d871e9909060109036832f01fc83f415fa0ca020403f90a10dee428c27a889911b201fc467868715b1026e02b8b5b02010086010939d05323ec425f807f13c60904175910114a6026c39a86211f31026e9d4819701361f2c3dc8ebe8137065c9d48e730f6239ba010c0d9053200840af809b052a1cd43c38719008a01fc31082c51562123463f806925b9026e0dd877f054e026a010c0d9052a0364022829900fe1cd431082c5055a0ba435386b5114a1e1c14487650042071413184e8855b0b142468272852b0b1414a42a78642480408e85190c3104266728109196d0a6614c81328547002c8364299a4a20bac310829901b211e402282c523de5022150ce8b1d1e) (ReplayFast.packedGroup 6 0x7e00f8fb8829718c436c401f803e41ea0a2d3c70289007e02380fd003e015c18990170247136437f84870bce141c24e80ab041241b49e387f315fd007e02380fd046e034437f84d9006602ac2f38487109e126c24e82091eb6117409193c70fd621e4199842f027e14842be801f076a0a7c0c6814b1e710a5605580d4846f00cc24386ff09b201e40558f4d202e12e40a192d1045e07542838801100a11742eb8821106a41b488a822502de08dc7f6414b88ba133401980e3243e075c0a5880126b22d1a149c6ff020f121c08342618dfe2ad424d826127c10a2e77483131e390a1637f8ab4808f011c77c410d81c606440e7810c84c3178426c897b08b2041a023d0631f72011c13080d3202d0986130906d04ce0a1402341078bc213640838610850b24cc3f984d90dfe09cc2f08ab5020f126c24e810684e70184189907a808f099c04c804684cf03f40678f4c820f018426690db110644d457b81cd05f2041a0abc2c5008a19d433d86430ea6055a131c0ef0e3909868718ef882df11bc0b784b90126137c37f8641089e4b4c8b3855d08ea36fc182806f0dcd08262f38208849f12d48fc424b8d024e12124c97b095a4f1a05bc49d0066149c7ad8431099a21e44288883016e3dbc36c42098dfe459c24e807589b2190403a88fa82eb01fc25b816d0d12067c1e986b6822708240e2408d8d1201fc25b809709b207142cd817d02da03a40d98175011902d6268816d21b6223c05a85b305f21e34089408da64e068c0464245a26a42ba0f7c79b093a126c24f84d903de13ec0d19414847f0ebc6634237a76603b2095c6910255038678484b508fa01440708a5b0a6a29ba107c48b109d083638082c51a0a090c2bb940883fb3be40f3c0cf01f9077e30d903683bb00047dd403f89ae00fa081c00120f902ce02b81028007040c81b400189a60bfc81782df0006000405941dba13a07541d14077983214146144023812e01dc01141d98b2e24dc98141d19fea2c0a047c1b3011d02c626880b0839312b4149411382264522092c125237503be2cc80ee803f007c10741af86f601fa0cfc64900fd065e09281de830307f403f417d824a076a0b6c6fd00fd023e04b808e82d300840c0412d83a61e0a03bc12d00ed054e17f852c816f200444280b68207134c0814125896e01fa089c4d900fd042e24887d282070bfc8799126820311f430f843681eb0b5412980f48017002c23140fd801641d207cc00b21650366005909a81af002c7db40c780163c6a060c00b216d02a600590288113002c835408180163c5202cc00b20a501067a5800b80160162007c3f90319002e005808101b20224151400b81ae003c02080c100163e02020c00f046e44a402080c71e7602247a7404180163c9a018c0ab01b5002e27580310152010437880fd00161bdc020c04100b313ac0cb80a88017002c27580a900fe003c89490ae8083020410584c70082016206cc04120f502a6054907c81af026400784eb019b008406d40a98152010437c800f0102033414a82a2819b131c275800f0042016612584f51126436c02c907a8187074483740a989d608fc0189062810313ac0078021202d01660ea840e80ab020482e4047804231aa020c00f22520a8a018c2a3001e438c151800f1d9a0104018907c8083003c2758020806300c402084eb0df2092c06d804720fe41ec7c090170bd21e3c0ea8d391b2a3aaa018c69300820fec07c907f049613d4018907a808f003c236924711ae01ac066864d12ae156496d4041a252003a01fc597038900661748328801f3be4007804109d6002c00c8059202e41b483e8f81053202a4080907a8033002c007804109d601fc80b906d20fe006483d808905310066275800f007e0372007c01920f6130c020803308c213ac007805920fa3e0437c80d709e5003e00c907b001e0104275807f20fe01547dc80c31f0203647f681af1f62011a06cc03308c2487c07181d7100231bc9ac87ee80ab003c06180548033003c020800b20da030c7c0801920fa02a408040d78206035a00cc00f001641b40618f81098e0104275807f003241fa02ac4eb00fe41fc7c0800f00820154023c0d9206d006637b8046801f3d3400784eb0032010480b907b0532044c02c4019801e01047a6846109d6405c00c807f00b241f40ec8f808033002c83690170066118483f84c5007e3e0402b8b0b04c6488400c933d024900fe005911920d9003e7a684eb001e093c020803308c241ec261803f2452225442884310216044e275824f20f6130c91488970566224c86d803f001641b4230842b00fe03f483f86f100623e045ad88e68217016483e817d1f01003e7a68041001641b40078101a5a641fa007c00b20da079c7f6820b08c2131487d86f7112a226444987f511b2436c79281131f02003c9a5824881f31314261908281e7067c07940d980ae163a054c05727ad011e0198461219a003c290813f2579010677c90630546010447c804680830104023907f001641b406190170152022483d4041808e002c83688f9008102a6005887720d90106005906d0082099c83f867f0dea01041308f4d001641b40168047041a11ac24e939f0ba6091431880a920f62dac3aa82df02a624fc14287290842107c43040a9801641b443b8046808341fc0239037008241f405480511f72)) (q (ReplayFast.packedGroup 6 0x3540338165012e121c26c80a7016e1a3c061809280cf059407484d9157a1e5404980a68083026405580d502ca010401c82df013a1fe441a87f300ce00e416f809d0ff220d43f98097090e1364347806901871a3c0b280430e2e14ec3a7932d0b02097c09d406780ce02de26c888321b6121c266806115ee0be437486310c76112c049853f0a76039a020c0990156010406a40698126019e84690ab02aa4092020cabd01d213640b28ab10f2a01a403380b7041e010424e81a3036102de55e8487058a03a40b28795261e0b7c04b84d9013213ec3c58415038a27fc17a853301de157433c86e119bd013e0279062816b02ac7f39134811b46a44c38eec809f013c83e4065a1b64f1c89a8ee503ae3c8a027c01f003a03f404684870bce213c24e80d309b202ac027906d003e058400e84cd00c201943f987f721b6220c9e3887d15ee0be43748631089614fc2be852122723baa032d1a9206d013e01c84870bce213c24e8f4302c206ec26c804f06421a0c0328521004a08f456287f710fa10cc2fd8281022902c602083b51b4d023600f801d01fa418c04c80ab01aa121c26c81650d8602ac047808d010637044d587f321b642e40728903226a4002041c083204a04dc061408380c2020c7ef80b105c64032058d21b0fe6436c77a902a810700e47e8900701061a52046c04301320c8416282a7047617ec08c808d028d029e81381552161024e44190db01d21334030913515ee073417c90e7076a1bac37389ff0c6214cc58980ee811f03a40978373036a023c3d086e51b4e18ec0ac81f1030e1c7467d92fd0a6603ba047c37103460612046c18f0a421ff203acabd00c6460c1bb878b064a07ec38e40738dfe179c14281ef093a2af4243806309b205840dd81f1021e1a0c38e828d0f3225ac0d591170dca1bac2ab88d121ed01260d681e08083121c1a08753133e2a4200ec01d01fa03447a64023890e4e3a00ed06300460434011801d015603f4067823680630aec1a08ac103d201cc42582a8803b008c0208031003e02ac11b816500860a140f78487008e0b1400e823b23fe071c0b1404782ca010c14281ef093a178437f848709c6012419c833f0a9e47fc13d8a90803b007c055823702ca010c14281ef093a178437f848709c62af41628ab102ae0c8411d801b00d24804141801d07760f4c32781fb014d0106055801f0046165c27180410bc208dc37f8285090e04ac0f78047009305940218a7d23fe1d4c3a8908a808f0a140f7849d003e02ac11b84e30b2e178409586ff26862ac400d806909c60c1417a81d9251a08b2011c01f008e008c09c868900fe12dc26c8093038a02ac0468201167e05b403c8b79090e05bc20a81c90c62190c03a901900ae13440588803110e012203acb3f01da01d4855845d1a4e073c7f74075967e03b40c085d70d1201fc25b84d9012607142c38079015613440ea92d1016a349c4028831116a08942d9807b0f1a33cc2e781ae8047011c09c80b700f2008c06e84d909721bfc243884f0bae40ac7ef805709a203942c580b11006201444388b50b6616c43c6853f089e134402b841b0fc219f4372863100931b648124023804601e400f80ab01ba1e2c0474023804640647ef805709a202c42c588010b56406a011c01f037e012403c80ab025e037446e86ff05ce01d401140b78272011c03c801f015604f406e84b9090e213c20a80ed0f16175c0a29091011e080485c9007039e1dec694408f8972121c42786ff009206cca2080b7011e059c2bb856b0b3207242cd8a1b0c8618ec38e827f02b20c94a0f41458f1603b420a86ff009202ac0ea92d1100a20d41128223027e063ca2080b70402015469440b7809203a40478fa9016e072209ec13d20f5037605580dc827b007c03c80ab01ba12e437f848719aa05bc0ea813d20d9008e02481bf01d20dcc04785990392190c31d90e90e3a008c7d4413d88ba13340198b0310b2364c40185fb0556221c0a58674827304f4023412f836a12b45879107040e4bcc09c81f104ee27fa046cb3f0092053c175808c824b05b40cf91b70249048e2cd80e91f524c3c3c385ef0d6d02de31d930e808f011c07e401fa0c6007c0868fb9016e04bc00f807f0246026409ec079052904be00f807f025e048e2f38122825f405c05b801f00fe12dc26c8689028604bc09e809320da05fc0e2412f80fe13640b68689028902de05b8fb8821b4d4403f40b7816e007c03f80d31df102de00f807f096e05b405b85e10c224c5c2448f0d00fe12dc0b68611091205f426c8689020e1fcc7748ee3021a24cc2c382691d9d02de00f807f016e07cc0c681810bae04bc12490e32049092604c801f033a24cc3f9824921c642aa124d0db0bae01fc25b84d90d1207548b280b505f2161c0d781c5012e4754492412f807a0a2c002807f096e13643448ee91e3a24cc0ea805b0fe63b8c05a8097025d07ce05b8273202d04f6055813d01a90636244846f1e19048e2438180816f007c03f80479e9a033c77c401fa0c641f407e8047016e007c0918248825707cc95a40f7833a1a0416f89290d421f0407b40b781fa007c14c85e501a2011c243828525a61bfc27180331eb61174149812b031a02dc43c813f157a10bc2908548853303f400f8047049301e40558237850a12e406a418d89c6117419982490fd5) (q (ReplayFast.packedGroup 6 0x13e0328069009e01cc02081270242077a034d017009e01cc83d8ef900ae02640558f9d01364174034821e80e700847dc4067894a12b40e5404f809e3fb2032c04f1ff23be402084d302a6008404c80ab00ca019c7da806982420352033cef903da0102032c2db2111013e010804f1f71018e7798fb2809f03f44c18ef900ae0104831907b08364ff2026c02101ad011e0008040806b3f5c010c0210156026406a800520fe00d402781de807f134c026907a806b00d40239129014a00fc027904d03b6018a027c03521c6013c83f4063806a011c05290a0809f00d4023805b009d006614380190511016e239820c809f00d4894803f12661fcc86d82ff00024594840404d83aa16d2024c01b203900d601a803f8042405a01ac0350092418a01ac04109a601340ce8047004200d404c80ab20da0184027881f007d013e139906c807f12d404b84d70bc200fc2cb80d50ba247140bb87690be22daa026cfed006a3f44836404992661fcc86d80490856006c892907e80930124215801b215a00048574049809224cc3f990db224a41b2024c9330fe6436c215801b0092075412240498856006c02393512175011e00280c1004202a402489330fe6436c02382ff22ca03e48948080809324cc3f990db224a0222023c021013202ac8f5402181fa0084020c00520fd00860108aad0bce121c01088010fea0104831898705a60b7c0ef907d096e46d43808621170101062438021020618ac77990368043007c77c401d8042031a002c01b000a03f42f3824e800b03f4002801b096a0a12002d017003a03f4002801b13064d12002d017000a0074055801b01fa02644c18fd3006a01048038fd1052a012485540418132035404b84b509b247140238176800b006c07e801d13060104002404982ee471423d84b509b2052493b85530c9a4c5a002cfb9006a0c4c002805b1fd9010600e809901fa02ac06a8041003601248e2404183aa134400d82df087e182c8368ef9012e12d40bb85310a6e09f49878a02806310dc2b4867a803b405c00d80fd130600740188041019e01347dc817b1fd9013676d81911dc501064c1882a8063007400d80fd13063d3406780311e3a401c0bd8fd2803b41ec02080fd003a3d32024c61f20f9007600d818f019e07544c18ef925a2201441a804901da177400e82248093006c23d92470a6e14c4026801b096a13644ff89f30c29010600d80fd012e11ec25a84d904ce01047b0924711ae011e298853713fe2d5c0e240418036260c018cef90047075426885dd03a200760a18fb8803702ac011801d0412006a00ec0d90036008c00e80ab04110076018807f003a01e404c93b68063008c01080808047007401180ab01320352011d0e30037006c37f80fc803f034c010401b8036008c836807f090e12dc42785e7082a007c055801d013203540b2804326a200c40208201032a071c12e88c31879010603f84b70d1213649a8801d003e025c05b81c50fe6166c0e4812524fe048a018c061099a0594021807f090e12dc42785e70d12136404c8041032a071c4d587f321b6220c57b82f9035e1ba4318863b089614fc018911f047607147d4811b0ed6454a020c07f096e1a2426c9351012e02dc0e287f3039226ac0c781228047418c00d807f09b212dc9a880ab003e007404c8487109e179c04780d50082008c83640418fe600a44d5402380c21334055801f00fe13649a88487096e213c2f38689011e059402190db11062bdc17c81af0dd218c431d844b0a7e00c488f823b038a1dac2ce8a810e2e3374011919a8063196432885810d6e14cc0cc401b81fa006c2f082850062007406981ef1e86007c020807505c2011c033804e808f010407e848700361784018801d0156007c26c8285093612740f781eb00ea0b848c180d302c2018c024921b0fe6436c02391170f3201a438e863b0dd2026417b806480d31c5429d854880cb433c3f1878b21160c3c822818b2119011e03181cd008e0be437486eb045a18ec3cc809080931784130804926c1010607e801b0bc200c400e801f01a63d0c055807300820194033c7f305264182032c099003e013c9dd808701c1013e00f8987011a0382020c0ab00e601048364047815e3c32020c1070fe64cec90d403181fa006c14281ef0bc2007c0318487015600c411b804302ca011c55e82c502ae18948ff871d12861e6488b4031850a07bc24e849b0bc23d0c26c80e9025608dc0218165008e4d0c53e8031063e10541b5401b81fa006c00f804101fa121c00d85e7109e1274069804f09b20074033936120ce26ac3f9806520e1019e07e801b009e007400f80ab05be019c0cd809f0fe6436c05a824080cf179c069816100924234855824d1ffd012616f921b0fe6220c86d878b090e213c24e84d90132133403093c715ee0a3c17c86e90dd60bd41188631089614fc548857d0c9e0c3c905811719f1010624385e7109e127424d816109b201240f280b126a9006e00e80990156035400e8099009e01040e38195015608043c5801b2172039402a8c4a803703f4027801d0082065416f809f0fe6436c243801f0156006c12e91352129006e3c582df02ca010c04c81c70d86020c1628ab1064a08ec00d81630236148413c85fb05ea1e12020c01d01fa007c0279063013202ac020935f212626ac3f987f9106a) (ReplayFast.packedGroup 6 0x344c180cb238a000c26d812d003e013c329800f038631b463a87bd18e5003e02b800108f612d4065843b001a000c26d800f02be004466f840502e602fc0fa8435009a3d746d7807b17ad01366d5807b009900466a68d4b0f7a353a007c001001a00440fb805f0b2e0a94007404f8002015c33b85570ae2013c0e1916b02be01f40288d4b1aa21eac6a7405180f6014203ecdb11b5e1eac6d5405197a62f643d58bd6809f313c634807b1731007e00084db0a0a11ec065801f1b7e195c3358a070b92270c9cf80bf053e337a01bc00100ae471423d8983096a032c21b853714ae4b3426d818f034e00dc05c812d0b92163201bc00100ae11ec21b8983096a032c96681a71056063c2988537087600340088a5709b604b401b8677111a1d4c17981a4806f000402780bf03ea00dc17983d925de0f6a01bc057006e060c2fa871c809f000405d82a5009d002e000847b086e000c25a8caf001632e42b88569174225dc03d866b18ad002e23d8cb3086e295c96691c500fe0004391847b195e260c25a80cb000610ac0288c8f230223c445f88890016110403e8ba127da15642b58cb1109e110c00f8cb518ae192c13585eb0c1d01f6000918111d645541a58723028604d418b826d0702319c17b8701002901466578051017201f203fc0010196405a028c13106ba0144896843680fb2e8403d8c56800b1ea4002407581d64052036c06d000101ce0008567279501ae150806b1d2a1ebc748406b8f521eec7494069845208d403487c50f7a39ba034c2351ce21f2c75e4065837a091a030c8330441006618e801880bb307460d87ad1801016e926800080b312c412a833280af025400040558ff61fe4469883501ed014e082884300dd014625a847d00a210e2027d28b030901366008ba500ee307420a83cb0f4e306a025c5030a0a3a12024ce6f251e3392023c09509b60712022c001019603f2021c0ad1529008601087c50f72364200ac4db012a3b1425d81010c3e14dc00a811080831a240b684db012a12ec23d861f0d6e10dc2988112807f12ec2a0816d09761a2435b819f03c63b14008805305de067c0ba83bd2372061405d81ae807b136c04a84fb02bd00e66738e71251e374201ac4c9099e41ca017c001018a03f2012c0c50001008e5ff8e55042a349a010cd6f0f5635b200fd3ed0115004e02e8012803b05b48cc4019836a0472000c0011f01001e7368e5d085a397a002cc2b0f4e30a2001cef9000203f40648f808003001483f80011e9a07f4001905d003a41ec00380fd0972082c00184d300321a4c2f08ab50de2142420a805501da3994010898b0422007c581402185ba0062001c003000f008407e400383ce3be4003805701fa06dc00c84b9250e000a003cfed004640dc77c81a91002200c15980fd1042021402b82e70096073c25c944119aa3ee40c780e3005e001c43d82510215008e77c80b3003100860689016803b00740fe801900821bcc3c7867f00ae201a00fc81b2625006e3e28e84803300640108ef88033001407e8487003e009401c92d1100a22d441a81d50b3e41fc01a907d003a03f47dc801b0bba008c07984d5007e063c82e853f0031006e831801b20d9007e012803903aa41fc02b907d003a007c59f80f520b900e683e80fd26a241ea01ac0fd003a4b1483e4025a02e007406880fc804303f4067801c803f03f481b801d20fa034480b81fd1f62063c9a8907b02f204cc011401d80023d3200dc03d08ba08ba00cc451001a4e2a00bc5950ed20712003c02f028601f40514001802e001c000935101f9005e023907c800f001c00b804f0042006430d8fae8033001c01a804e800f007c04c80ab01b6005c00f8007009e00649a8801d0856006c01287f321b644d4892908303aa4072012c21f24350076215801b0381006600384b70912059400b801f013201ac999927900ca4b64874854b02821c04682863d11b619642a9801905de071c9b3811c803300647cd871d0efe1ada00cc32304c9005e00b806b1562005c003805b0099005e010801d01ae00740228007009e10ac00d84890e020b14310867b0cea00e43a9874f05d2006400b80250bee057201cc621058a1c0424480451416096467f8b850d164bd200ec043003a007c02780390856006c82e805920e64074266806105b63f440d080491f9a3fc484181cd00d1016602c905c80d3135c2f081d880b34e440274043813205a200eca63000f50ec00391f1009d001e027842b003601e400380d30039001e027842b0036001c16f9084800f013c215801b203a013c215801b0086012485d804f0856006c0219073009e0264215801b00d2001c02c903d009e486c3f990db226a073401c8fd100d210ac00d8ff102ca178426b8f3703b101660b48058809310ac00d869520e5010e02780070856006c034816504864162003c04f0856006c00386072179001e03481650086013c215801b00e6012490d827904e21fec3f98521000e20ec1378311023e03a47f84049809e10ac0244073855601a40b28043009e486c13c87fb0fee148441d887d0562116411d811b031e094c0504069809e10ac00d802100d100d6215801b006901a60ee8fbc809f0264055804f01990196999865124f1018e7d389832025013e039898320c50006020800120fa03f40278c6113063be4020802100c5)))) (q (q (ReplayFast.packedGroup 6 0x5c11f80291056480403a8114805700346b980ff1ae1002e1fa802715320d8c247841508b203f4005804f00820ed43d0937300561612027c4590406171c2c1400d801a03f2021c0810011003600680238006008602a8008801b000c00684f909f60084036804f00fe008c03c800900c601c42b2864f008501fe026807f0005013e010800d009a000c027807f82e60d9454c801a809f1f043e684f90006008c045804e8043003427d84fd009a01fc6be80211b1225bc0b5407f801a13f427c84fb000601fc73f807b0116305a03fc00d096e13f427c84fb006201fc001808d0f8a022c048408d804a12dc17a803109fa126c026808d007239c40c7836515320ebc0c48d430afe393a046c025096e0bd427c84fd0936013400187ab011a008c03d8c0301171594045408d86ca25bc54c928f075e35140c48ce90afe394203fc04d00ce37446e187c50f56368c4b78dd280cf019c83f406d8006155c04540678de641f2006c08d0019006e02f8008801b003400d804d02e60fd402f80658012000a010cd8b1b121eac6be401b802a006c378802100c9006e00a801b00fe008655a80828037000c281865300d900360268003002a259c047808d0042019403f85030012006c031807b0aca0032032c6f1044e019200dc01b1cb6019c72e401b80363a0c3dc8e9480371eb400d409198563a3403d8d88811f01bc00b879e811b1404001855d0117018c004408784ae081203fc07f00ca1f143dc8ec080ff019473987ab1ce1019e3d58e5480b318f4038403181fa0094a1d8f4c8047007427d84f909fa000c0118e7f1cae0874606800900c615943e58e8a804712dc83e84fb09f2000c00480630062008c2b28066806313f402c849d007e00c4379907e80b313e4001800900c613ec27e807f0b8e100c02c800300121d8402a87a480ff13e4001800900e2017c15284010dc60c1a011c07f00462edc10b8c0a80ff04fc011821d042634aa033c06704ea395202cc059269101de32c806d80e20022033c7cd052d016614d87cd0f82396a027cc0700f635b2021c0430f86096c7524043980201ec6b4403584564a3a002c775000900ce0bf80768063013c37540178062005a014c04123c5007603f80fc80274d147a6400981fa01340448009002641b403c845d202e41f446f9037003a17ec16f921b240e1fec3fb852110da0acc02c831106420eac82e401d8fae01e2009c0871f7100260438fb901fa12dc03c8089009a00cc00482ab20da11742588a9500260b4c3f685fb033e1fd4428907f13562cbc021870119fe063c01485210a7e1ae4033878126a5002607e87010112013403c9351003a4174836800900ee0724318901720f6068426489ab262a1b62004c079011203f49a88015090e46d4836845d0e02013400080090aee15a43a980350cea17ec310832726621f7a00ed06d01fa1c042438015236a0224026807908ba01b400e813f0aee0ccc33d87ed0bf6064a036c07908ba03f43808487002a46d49a88089009a000400485690aba1d3c01a86750bf6184c3ef802906e6098a01ac74f01fa005424391b50aba15a403c845d0e024d4425b80890c62193c9a982d324361fcc441925524f600d4841400981fa1c0400a867914f619ec035833f066e0cec152863f0c3a0024987806c803b03f400a8487236a4d4438084b700f201dc0e4863b003a19ec2fd861d0fbe4c3c014401d8ad2193c0ba801d164e067a044c0fd004a3d32043d06d005e01e407e8f4d1e5e01fa03cd063001603f202ac47100a9001e3c7800680af01e406f40218042053201ec05703fd000601e8000810b147c0004047808e000200bc057002d020e02b815e8103444c000406f80ae01ba004c057001101f602b81f880ef065c0004071a73e0002031d22b0001017e51d800080bb4be400040558c520002028c05703a5013e2738000809b032c000404183ee000201fc0bb000100de05e800080631394000401589b60002007c0710001002e005861f20fa009400592c700fe000c4c185fb1e9a3ee4007814300a9003e8d489331f5d003602e800d18661f14604400d8f561ee4603400b800212d423d84370a6e002c006853114ae4b344c180cb19fa0bcc37f800100ae136c09685070ad2003c00086710c7627fc9878046801f070c4158c7118e61eec63a400d8002002c23d84b5087600340b68611007e0102005c00f0e02000402b84db08f6003c21b85310a6e12d452b89830196471428386110ad200f401880b90b9219c400a8b711f320a741c0939302260f4c1de82c902e20d0c000847b086e136c25a85070aa615ac2b485d7019610ac0058037009e01347518c2d1d7e388c09482190ebd01363d98e1f00ee3ad40268e4c809f300c7348e0d1cde38a44879179059500de01b87af0f6e39ac6028e0f1c56013616592ab23b100de01b8e2f1cee39b46048e1305961c8c8c840378f9230c4713821901f6018a005c00108f610dc26d84b50a0e15a400581090f6e1f2467640318002136c23d84b50062141a007c00108f610dc25a84db001e141c2b4867b00ae000425a847b09b610dc29b800f0a0e04b4308803d0ad2295c06591c50b92041200fc1b9003e1ef43d887cb1cf1007e00f87b90f8a3b0a00fce750f5639da007c057000211ec52b92cd05e633f401b85050de210dc29b84b50876) (ReplayFast.packedGroup 4 0x1cc0a180191f71004e27d85010c2100460058017001a004c03d801100d5004e004801d01fa00942f080790bae2a641b183f5039a123c20a820300e6006400980611e99005e01b85bf0bd213ec01e40118a0203f2005ca9906c60d64006800b002201ec00b8027005203f454c8359007e101427c80230f821ef46fb8e1f02b6373c00e821b0091008e54c835907ea00dc0158ebd0f6a008c0478ec2805710541c084050f8e3884078917d007100a611987c10f7a3a2a013c3f5006e03f42818029004e1eac3de8e92804f3a443d88e94802f2a641ac8363002201ec00b8e83004e140c07e402780f63a0c07e800909f24c5a00bca9906b20d8c008807b002e3a0407e84f90a064c5c004401795320d641b1801100f61e9c3dd80170472012c07e40178f762a641ac8363002201ec1a183f5006e00fc20a8381004e005c73f8e191bd6056c1488dc3006a03f41d782cf09f238fc07d806f07d24a942e3884d02a23a7a008c03f0022306c5ee8be51832056c3d387bb17a6307401d8c1680230fd401b803f002230bc3e387b1185630cc014c027002f01f427e80fc80231f043d587bd18522f7c6188beb0076056c5ea400b801a021c005802b005e0fd40068087004e2a641b18359006e015c27c8503008e023c3448031002200d417982cf00de)) (q (ReplayFast.packedGroup 3 0x1dd4125800300120154033400b8002294c02e8ec8800b03f4000877f0f02019423880592612018a000c045000a00041b08a9900061b7400d400581fa000c0048005002a0004007800b00220154041805d011d002e32c8084800b000c27c800109f613f403b80688003011400180fd001a0014008800100d2002c27e80150dfe020a000c00d000a004400b80fd002a13ec28285e100a6010c0004011803e0044082400b80b60022002c0fd000600840028003001205cc02f40058006002c00280118a0a03f2002c00b002e2a641b1800d0022004c5e88005179d004e0058a9906c60fd4247841501fa004c1018009003a) (q (ReplayFast.packedGroup 1 0x1e2c25b8051169e46dc0268415000601e4004907b001e00cc238800b000e41fa006c0fd000a00049a8878a800b001483e800501fa000c044802d0002) (ReplayFast.packedGroup 0 0x5000203b400e4001801a001400080fd002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33825 : (runProg 6 (evenMask 217) (s33825,get4 s33825 0) p33825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h72 h85 h88 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6469 u24 24) u46 46) u88 88) u110 110)
  have u89 := (R (R (R (R Z6470 u24 24) u46 46) u88 88) u110 110)
  have u59 := (R (R (R (R Z6471 u24 24) u46 46) u88 88) u110 110)
  have u123 := (R (R (R (R Z6472 u24 24) u46 46) u88 88) u110 110)
  have u64 := (R (R (R (R (R Z7677 u24 24) u46 46) u88 88) u110 110) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7367,(R u1 Z3 1)⟩,⟨Z772,Z4308,Z772,Z772⟩,⟨(R u91 Z1597 91),Z5005,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2551,Z5590,Z2551,Z2551⟩⟩,⟨⟨(R Z164 u8 8),Z3641,(R (R Z7679 u24 24) u88 88),(R Z164 u8 8)⟩,⟨Z929,Z4446,Z929,Z929⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5107,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5771,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨(R u72 Z2055 72),Z5219,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u116 Z2897 116),(R (R Z6833 u46 46) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z647,Z4172,Z647,Z647⟩,⟨Z1500,Z4714,Z1500,Z1500⟩,⟨(R u108 Z2273 108),Z5401,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3202,(R (R (R (R Z7112 u24 24) u46 46) u88 88) u110 110),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R (R Z7447 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R Z799 u8 8),Z4342,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5044,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2580 116),Z5648,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3713,(R (R Z7757 u46 46) u110 110),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5131,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2778 u38 38),Z5829,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z4074,Z510,Z510⟩,⟨Z1350,Z4612,Z1350,Z1350⟩,⟨Z2117,Z5253,Z2117,Z2117⟩,⟨(R u57 Z2947 57),(R (R Z6872 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,Z4204,Z685,Z685⟩,⟨Z1516,Z4910,Z1516,Z1516⟩,⟨Z2385,Z5453,Z2385,Z2385⟩,⟨(R (R Z3260 u123 123) u128 128),Z7183,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,Z7513,(R u65 Z62 65)⟩,⟨(R u72 Z817 72),Z4378,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1765,Z5066,Z1765,Z1765⟩,⟨(R u116 Z2626 116),Z5690,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3782,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1029,Z4514,Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z5156,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z5871,Z2805,Z2805⟩⟩,⟨⟨Z570,Z4108,Z570,Z570⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4648,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2191 u44 44) u59 59),Z5305,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u121 Z2979 121),(R (R Z6947 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z718,Z4240,Z718,Z718⟩,⟨Z1537,Z4932,Z1537,Z1537⟩,⟨Z2420,Z5488,Z2420,Z2420⟩,⟨(R u64 Z3278 64),(R (R Z7242 u46 46) u110 110),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R (R Z7643 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z883,Z4412,Z883,Z883⟩,⟨Z1831,Z5088,Z1831,Z1831⟩,⟨(R u116 Z2686 116),Z5734,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z406,Z3839,Z406,Z406⟩,⟨Z1112,Z4546,Z1112,Z1112⟩,⟨(R u101 Z1997 101),Z5184,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2843,Z6769,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z604 108),Z4140,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),Z4680,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2257 108),Z5357,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3132 121),(R (R Z7022 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4276,Z751,Z751⟩,⟨(R u27 Z1554 27),Z4979,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2466 108),Z5549,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3333,Z7309,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R (R Z7385 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z776,Z4316,Z776,Z776⟩,⟨(R Z1627 u24 24),Z5011,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2561,Z5595,Z2561,Z2561⟩⟩,⟨⟨(R u72 Z178 72),Z3656,(R (R Z7691 u46 46) u110 110),(R u72 Z178 72)⟩,⟨Z933,Z4454,Z933,Z933⟩,⟨(R u108 Z1862 108),Z5113,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u101 Z2729 101),Z5782,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z4051,Z484,Z484⟩,⟨(R (R Z1197 u85 85) u88 88),Z4588,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2064,Z5235,Z2064,Z2064⟩,⟨(R u57 Z2917 57),Z6845,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z668,Z4180,Z668,Z668⟩,⟨Z1504,Z4722,Z1504,Z1504⟩,⟨(R u37 Z2290 37),Z5413,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7128,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3460,(R (R Z7462 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R u72 Z805 72),Z4352,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5051,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,Z5659,Z2585,Z2585⟩⟩,⟨⟨Z298,Z3719,Z7773,Z298⟩,⟨Z985,Z4490,Z985,Z985⟩,⟨(R u101 Z1898 101),Z5135,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2790,Z5848,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z522 27),Z4082,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u89 89),Z4620,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2139 u44 44) u46 46),Z5266,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z6895 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z695 u46 46),Z4212,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1520,Z4916,Z1520,Z1520⟩,⟨Z2394,Z5463,Z2394,Z2394⟩,⟨(R u64 Z3266 64),Z7192,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7520,(R u65 Z66 65)⟩,⟨(R u72 Z821 72),Z4386,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1788,Z5070,Z1788,Z1788⟩,⟨Z2639,Z5699,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z386 72),Z3789,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1036 u88 88),Z4522,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1969 37),Z5168,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2815,Z6721,Z2815,Z2815⟩⟩,⟨⟨Z586,Z4116,Z586,Z586⟩,⟨(R u27 Z1397 27),Z4656,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2197 108),Z5318,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2998,(R (R Z6973 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R Z722 u110 110),Z4248,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1541,Z4940,Z1541,Z1541⟩,⟨Z2428,Z5496,Z2428,Z2428⟩,⟨(R u64 Z3282 64),Z7255,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R (R Z7650 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z896,Z4420,Z896,Z896⟩,⟨(R u108 Z1846 108),Z5092,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2690 116),Z5739,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1139,Z4554,Z1139,Z1139⟩,⟨Z2009,Z5189,Z2009,Z2009⟩,⟨Z2855,(R (R Z6787 u46 46) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z609 108),Z4148,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1429 91),Z4688,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2261 108),Z5366,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3142 121),Z7043,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,Z4284,Z755,Z755⟩,⟨(R u27 Z1564 27),Z4986,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u110 110) u128 128),Z5567,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3341,(R (R Z7334 u24 24) u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7408,(R u65 Z21 65)⟩,⟨Z781,Z4324,Z781,Z781⟩,⟨(R (R Z1654 u88 88) u128 128),Z5034,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2567 u52 52),Z5606,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z191,Z3670,(R (R Z7718 u46 46) u110 110),Z191⟩,⟨(R u27 Z941 27),Z4462,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1882 37),Z5119,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),Z5786,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,⟨Z1307,Z4596,Z1307,Z1307⟩,⟨(R u57 Z2076 57),Z5240,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6853,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z672,Z4188,Z672,Z672⟩,⟨Z1508,Z4730,Z1508,Z1508⟩,⟨(R Z2299 u46 46),Z5417,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u64 Z3220 64),(R (R Z7158 u46 46) u110 110),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3469,(R (R Z7502 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z809,Z4360,Z809,Z809⟩,⟨(R Z1735 u38 38),Z5055,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z5666,Z2594,Z2594⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3739,Z7788,(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4498,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1903 101),Z5140,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2796,Z5852,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z546 91),Z4090,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),Z4628,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2145 108),Z5289,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),(R (R Z6911 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z700,Z4222,Z700,Z700⟩,⟨Z1529,Z4923,Z1529,Z1529⟩,⟨Z2404,Z5472,Z2404,Z2404⟩,⟨(R u64 Z3270 64),Z7204,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7543,(R u65 Z70 65)⟩,⟨Z830,Z4396,Z830,Z830⟩,⟨Z1813,Z5074,Z1813,Z1813⟩,⟨(R u116 Z2677 116),Z5704,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z394 72),Z3813,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4530,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5174,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,(R (R Z6736 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z590 u44 44),Z4124,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1401 27),Z4664,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2222 u123 123),Z5326,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u108 Z3094 108),(R (R Z6979 u24 24) u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z728,Z4256,Z728,Z728⟩,⟨Z1545,Z4951,Z1545,Z1545⟩,⟨Z2432,Z5504,Z2432,Z2432⟩,⟨Z3317,Z7267,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7657 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z906,Z4428,Z906,Z906⟩,⟨(R u116 Z1850 116),Z5098,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2694 116),Z5748,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z455 u89 89),Z3862,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4564,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5196,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2859,(R (R Z6800 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨Z1476,Z4698,Z1476,Z1476⟩,⟨(R u108 Z2265 108),Z5375,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3150 121),Z7058,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨(R u91 Z1580 91),Z4993,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z5575,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3359,(R (R Z7341 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R (R Z7429 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z789,Z4332,Z789,Z789⟩,⟨(R (R Z1658 u88 88) u128 128),Z5039,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2574,Z5634,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3694,Z7739,Z247⟩,⟨(R u27 Z956 27),Z4470,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1890 101),Z5124,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2768,Z5800,Z2768,Z2768⟩⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,⟨(R Z1331 u25 25),Z4604,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u121 Z2100 121),Z5245,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z6860,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z677,Z4196,Z677,Z677⟩,⟨Z1512,Z4906,Z1512,Z1512⟩,⟨(R u101 Z2320 101),Z5443,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3251,Z7177,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z7507 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z813,Z4368,Z813,Z813⟩,⟨Z1760,Z5060,Z1760,Z1760⟩,⟨(R (R Z2619 u52 52) u59 59),Z5684,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u72 Z331 72),Z3763,(R (R Z7834 u46 46) u110 110),(R u72 Z331 72)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4506,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1935 101),Z5145,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2801,Z5862,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z4100,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z4640,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2158 108),Z5294,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2975 121),(R (R Z6926 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z708,Z4230,Z708,Z708⟩,⟨Z1533,Z4928,Z1533,Z1533⟩,⟨Z2414,Z5480,Z2414,Z2414⟩,⟨(R u64 Z3274 64),(R (R (R (R Z7232 u24 24) u46 46) u88 88) u110 110),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R (R Z7555 u46 46) u110 110),(R u1 Z90 1)⟩,⟨(R u65 Z859 65),Z4404,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,Z5082,Z1818,Z1818⟩,⟨(R u116 Z2682 116),Z5714,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3824,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u21 Z1102 21),Z4538,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1987 101),Z5178,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2838,Z6755,Z2838,Z2838⟩⟩,⟨⟨(R u108 Z595 108),Z4134,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),Z4672,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2253 108),Z5338,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3111 57),Z6996,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z744,Z4264,Z744,Z744⟩,⟨Z1550,Z4965,Z1550,Z1550⟩,⟨(R u64 Z2443 64),Z5508,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3323,Z7285,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R Z7665 u24 24) u88 88),Z141⟩,⟨Z918,Z4436,Z918,Z918⟩,⟨(R u116 Z1854 116),Z5102,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2698 116),Z5752,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨Z1148,Z4572,Z1148,Z1148⟩,⟨(R u72 Z2050 72),Z5213,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u64 Z2873 64),(R (R (R (R Z6823 u24 24) u46 46) u88 88) u110 110),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z630,Z4164,Z630,Z630⟩,⟨(R (R Z1495 u85 85) u89 89),Z4706,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2269 108),Z5397,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3167,(R (R Z7089 u46 46) u110 110),Z3167,Z3167⟩⟩,⟨⟨Z766,Z4300,Z766,Z766⟩,⟨(R u91 Z1590 91),Z4997,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z5582,Z2537,Z2537⟩,⟨Z3376,(R (R Z7356 u46 46) u110 110),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,Z7368,(R u1 Z6 1)⟩,⟨Z773,Z4310,Z773,Z773⟩,⟨(R u91 Z1598 91),Z5008,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2558,Z5591,Z2558,Z2558⟩⟩,⟨⟨(R Z166 u8 8),Z3642,(R (R Z7680 u24 24) u88 88),(R Z166 u8 8)⟩,⟨Z930,Z4448,Z930,Z930⟩,⟨(R u108 Z1859 108),Z5108,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),Z5772,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1194,Z4582,Z1194,Z1194⟩,⟨(R u72 Z2056 72),Z5220,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6839,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z660,Z4174,Z660,Z660⟩,⟨Z1501,Z4716,Z1501,Z1501⟩,⟨(R u108 Z2274 108),Z5402,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7113 u24 24) u88 88),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7448,(R u65 Z30 65)⟩,⟨(R Z801 u8 8),Z4344,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5045,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2581 116),Z5649,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3715,Z7761,(R u72 Z285 72)⟩,⟨(R u91 Z979 91),Z4482,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z5132,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u38 38),Z5834,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z511,Z4076,Z511,Z511⟩,⟨Z1352,Z4614,Z1352,Z1352⟩,⟨Z2126,Z5255,Z2126,Z2126⟩,⟨(R u57 Z2948 57),Z6875,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z688,Z4206,Z688,Z688⟩,⟨Z1517,Z4913,Z1517,Z1517⟩,⟨Z2388,Z5460,Z2388,Z2388⟩,⟨(R (R Z3262 u123 123) u128 128),Z7186,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R (R Z7516 u46 46) u110 110),(R u65 Z63 65)⟩,⟨(R u72 Z818 72),Z4380,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1773,Z5067,Z1773,Z1773⟩,⟨(R u116 Z2627 116),Z5693,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u72 Z381 72),Z3783,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u116 Z1030 116),Z4516,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1960 37),Z5161,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z5872,Z2806,Z2806⟩⟩,⟨⟨Z576,Z4110,Z576,Z576⟩,⟨Z1394,Z4650,Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u59 59),Z5308,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2980 121),Z6948,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4242,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1538,Z4934,Z1538,Z1538⟩,⟨Z2424,Z5490,Z2424,Z2424⟩,⟨(R u64 Z3279 64),Z7243,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R (R (R (R Z7646 u24 24) u46 46) u88 88) u110 110),(R u1 Z103 1)⟩,⟨Z887,Z4414,Z887,Z887⟩,⟨(R (R Z1839 u44 44) u52 52),Z5089,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2687 116),Z5735,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3840,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z5185,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,(R (R Z6773 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z605,Z4142,Z605,Z605⟩,⟨(R u91 Z1426 91),Z4682,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2258 108),Z5358,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3136 121),(R (R Z7024 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,Z4278,Z752,Z752⟩,⟨(R u27 Z1558 27),Z4983,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2468 108),Z5550,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3335,(R (R Z7314 u46 46) u110 110),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R Z7386 u46 46) u110 110),(R (R u1 Z18 1) u5 5)⟩,⟨Z777,Z4318,Z777,Z777⟩,⟨Z1635,Z5014,Z1635,Z1635⟩,⟨(R Z2562 u52 52),Z5596,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u72 Z184 72),Z3658,Z7694,(R u72 Z184 72)⟩,⟨Z934,Z4456,Z934,Z934⟩,⟨(R u116 Z1863 116),Z5114,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u101 Z2732 101),Z5783,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z4052,Z485,Z485⟩,⟨(R (R Z1198 u85 85) u88 88),Z4590,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5237,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2923 57),Z6848,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1505,Z4724,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z5414,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7131 u46 46) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R (R Z7474 u46 46) u110 110),(R u65 Z34 65)⟩,⟨Z806,Z4354,Z806,Z806⟩,⟨Z1712,Z5052,Z1712,Z1712⟩,⟨Z2586,Z5660,Z2586,Z2586⟩⟩,⟨⟨Z300,Z3721,(R (R Z7782 u46 46) u110 110),Z300⟩,⟨Z989,Z4492,Z989,Z989⟩,⟨(R u101 Z1899 101),Z5136,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,Z5849,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1357 u89 89),Z4622,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5270,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2952 57),Z6899,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z697 u46 46),Z4214,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1526,Z4918,Z1526,Z1526⟩,⟨Z2398,Z5466,Z2398,Z2398⟩,⟨(R u64 Z3267 64),(R (R Z7196 u46 46) u110 110),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7522,(R u65 Z67 65)⟩,⟨Z822,Z4388,Z822,Z822⟩,⟨Z1791,Z5071,Z1791,Z1791⟩,⟨(R Z2646 u123 123),Z5700,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u72 Z388 72),Z3791,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u21 Z1044 21),Z4524,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1970 37),Z5170,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z6722,Z2824,Z2824⟩⟩,⟨⟨(R Z587 u44 44),Z4118,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1398 27),Z4658,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2198 108),Z5320,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3052,(R (R Z6974 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u110 110),Z4250,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1542,Z4947,Z1542,Z1542⟩,⟨Z2429,Z5497,Z2429,Z2429⟩,⟨(R u64 Z3283 64),(R (R Z7259 u46 46) u110 110),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R (R Z7652 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z898,Z4422,Z898,Z898⟩,⟨(R u116 Z1847 116),Z5093,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2691 116),Z5740,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,Z4556,Z1140,Z1140⟩,⟨Z2011,Z5190,Z2011,Z2011⟩,⟨Z2856,(R (R Z6794 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u108 Z610 108),Z4150,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1446,Z4690,Z1446,Z1446⟩,⟨(R u108 Z2262 108),Z5369,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3143 121),(R (R Z7047 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,Z4286,Z757,Z757⟩,⟨(R u27 Z1565 27),Z4988,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2488,Z5568,Z2488,Z2488⟩,⟨Z3351,(R (R Z7335 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R (R Z7424 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z783,Z4326,Z783,Z783⟩,⟨(R Z1655 u128 128),Z5036,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2568 116),Z5607,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,(R (R Z7720 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z945 27),Z4464,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z5120,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,Z5787,Z2753,Z2753⟩⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,⟨(R Z1328 u25 25),Z4598,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u57 Z2083 57),Z5241,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2931 121),Z6854,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z673,Z4190,Z673,Z673⟩,⟨Z1509,Z4732,Z1509,Z1509⟩,⟨(R u101 Z2313 101),Z5431,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z3221 64),(R (R Z7160 u46 46) u110 110),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,(R (R Z7503 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z810,Z4362,Z810,Z810⟩,⟨(R Z1737 u38 38),Z5056,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2615 u52 52) u59 59),Z5667,(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3750,(R (R Z7803 u46 46) u110 110),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4500,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1904 101),Z5142,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,Z5854,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),Z4094,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4634,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2147 108),Z5290,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),Z6912,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z702,Z4224,Z702,Z702⟩,⟨Z1530,Z4924,Z1530,Z1530⟩,⟨Z2406,Z5473,Z2406,Z2406⟩,⟨(R u64 Z3271 64),(R (R Z7209 u46 46) u110 110),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,Z7544,(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4398,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1814,Z5075,Z1814,Z1814⟩,⟨(R u116 Z2678 116),Z5705,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u72 Z397 72),Z3816,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1095,Z4532,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z5175,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,(R (R Z6742 u46 46) u110 110),Z2831,Z2831⟩⟩,⟨⟨(R Z591 u44 44),Z4126,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1402 27),Z4666,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2250 108),Z5327,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6980 u24 24) u88 88),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z729,Z4258,Z729,Z729⟩,⟨Z1546,Z4959,Z1546,Z1546⟩,⟨Z2433,Z5505,Z2433,Z2433⟩,⟨Z3319,(R (R Z7278 u46 46) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7658 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z908,Z4430,Z908,Z908⟩,⟨Z1851,Z5099,Z1851,Z1851⟩,⟨(R u116 Z2695 116),Z5749,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R (R Z1144 u85 85) u88 88),Z4566,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5197,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u64 Z2861 64),Z6803,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,⟨Z1483,Z4700,Z1483,Z1483⟩,⟨(R u108 Z2266 108),Z5379,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3155,(R (R Z7070 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨Z763,Z4294,Z763,Z763⟩,⟨(R u91 Z1584 91),Z4994,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z5578,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3372,(R (R Z7347 u46 46) u110 110),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z7431 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z790,Z4334,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5040,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2577,Z5636,Z2577,Z2577⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3696,(R (R Z7742 u46 46) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z4472,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z5125,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,Z5805,Z2771,Z2771⟩⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,⟨Z1344,Z4606,Z1344,Z1344⟩,⟨(R u121 Z2102 121),Z5248,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),Z6861,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z4198,Z679,Z679⟩,⟨Z1513,Z4907,Z1513,Z1513⟩,⟨(R u101 Z2322 101),Z5445,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3257,Z7178,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z7509 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u72 Z814 72),Z4370,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1761,Z5061,Z1761,Z1761⟩,⟨(R u116 Z2621 116),Z5687,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u72 Z334 72),Z3775,(R (R Z7835 u46 46) u110 110),(R u72 Z334 72)⟩,⟨Z1018,Z4508,Z1018,Z1018⟩,⟨(R u101 Z1937 101),Z5146,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2802,Z5866,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),Z4102,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z4642,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z5298,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),(R (R Z6934 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z709,Z4232,Z709,Z709⟩,⟨Z1534,Z4929,Z1534,Z1534⟩,⟨Z2415,Z5481,Z2415,Z2415⟩,⟨(R u64 Z3275 64),(R (R Z7235 u24 24) u88 88),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R (R Z7633 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u65 Z866 65),Z4406,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,Z5083,Z1819,Z1819⟩,⟨(R u116 Z2683 116),Z5715,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3830,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u21 Z1103 21),Z4540,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1988 101),Z5180,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2839,(R (R Z6758 u46 46) u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u108 Z598 108),Z4135,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1422 91),Z4674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2254 108),Z5340,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3112 57),(R (R Z7003 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z745,Z4266,Z745,Z745⟩,⟨Z1551,Z4967,Z1551,Z1551⟩,⟨Z2444,Z5516,Z2444,Z2444⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3633,(R (R (R (R Z7673 u24 24) u46 46) u88 88) u110 110),Z161⟩,⟨Z920,Z4438,Z920,Z920⟩,⟨(R u108 Z1855 108),Z5103,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2699 116),Z5760,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,⟨(R u21 Z1160 21),Z4574,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u72 Z2052 72),Z5214,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u116 Z2886 116),(R (R Z6824 u24 24) u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z634,Z4166,Z634,Z634⟩,⟨(R Z1496 u89 89),Z4708,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2270 108),Z5398,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 Z3173 64),(R (R Z7108 u24 24) u88 88),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z768,Z4302,Z768,Z768⟩,⟨(R u91 Z1591 91),Z4999,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z5587,Z2541,Z2541⟩,⟨Z3378,Z7357,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R (R Z7371 u46 46) u110 110),(R u1 Z9 1)⟩,⟨Z774,Z4312,Z774,Z774⟩,⟨Z1606,Z5009,Z1606,Z1606⟩,⟨Z2559,Z5592,Z2559,Z2559⟩⟩,⟨⟨(R Z167 u8 8),Z3644,(R (R Z7685 u24 24) u88 88),(R Z167 u8 8)⟩,⟨Z931,Z4450,Z931,Z931⟩,⟨(R u116 Z1860 116),Z5110,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2714 37),Z5773,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z480,Z3891,Z480,Z480⟩,⟨(R (R Z1195 u85 85) u88 88),Z4584,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2057 72),Z5221,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2915 57),Z6840,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z665,Z4176,Z665,Z665⟩,⟨Z1502,Z4718,Z1502,Z1502⟩,⟨(R u108 Z2275 108),Z5403,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3206 u128 128),(R (R Z7115 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R (R Z7455 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R Z802 u8 8),Z4346,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5048,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2582 116),Z5650,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3716,(R (R Z7770 u46 46) u110 110),(R u72 Z287 72)⟩,⟨(R u91 Z980 91),Z4486,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5133,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,Z5841,Z2784,Z2784⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨Z1353,Z4616,Z1353,Z1353⟩,⟨Z2137,Z5256,Z2137,Z2137⟩,⟨(R u57 Z2949 57),Z6876,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z692,Z4208,Z692,Z692⟩,⟨Z1518,Z4914,Z1518,Z1518⟩,⟨Z2389,Z5461,Z2389,Z2389⟩,⟨(R Z3263 u123 123),Z7188,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,Z7517,(R u65 Z64 65)⟩,⟨Z819,Z4382,Z819,Z819⟩,⟨Z1786,Z5068,Z1786,Z1786⟩,⟨(R u116 Z2630 116),Z5695,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u72 Z383 72),Z3784,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u116 Z1031 116),Z4518,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1961 37),Z5163,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2811,Z6715,Z2811,Z2811⟩⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,⟨(R u27 Z1395 27),Z4652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5309,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2981 121),(R (R Z6953 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z720 u110 110),Z4244,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1539,Z4935,Z1539,Z1539⟩,⟨Z2425,Z5491,Z2425,Z2425⟩,⟨(R u64 Z3280 64),(R (R Z7251 u46 46) u110 110),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R (R Z7647 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z892,Z4416,Z892,Z892⟩,⟨(R (R Z1843 u44 44) u52 52),Z5090,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2688 116),Z5736,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3841,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1115,Z4550,Z1115,Z1115⟩,⟨(R u101 Z1999 101),Z5187,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,Z6776,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z606 108),Z4144,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z4684,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2259 108),Z5360,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3137 121),Z7037,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z753,Z4280,Z753,Z753⟩,⟨(R u27 Z1559 27),Z4984,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2470,Z5557,Z2470,Z2470⟩,⟨Z3337,Z7317,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R (R Z7399 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z778,Z4320,Z778,Z778⟩,⟨Z1644,Z5017,Z1644,Z1644⟩,⟨(R Z2563 u52 52),Z5604,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z185 72),Z3661,(R (R Z7699 u46 46) u110 110),(R u72 Z185 72)⟩,⟨Z935,Z4458,Z935,Z935⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5115,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 Z2734 101),Z5784,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z488,Z4054,Z488,Z488⟩,⟨(R Z1199 u88 88),Z4592,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u57 Z2070 57),Z5238,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2924 57),(R (R Z6850 u46 46) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z670,Z4184,Z670,Z670⟩,⟨Z1506,Z4726,Z1506,Z1506⟩,⟨(R u37 Z2294 37),Z5415,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3211,Z7132,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7476 u46 46) u110 110),(R u1 Z36 1)⟩,⟨Z807,Z4356,Z807,Z807⟩,⟨Z1726,Z5053,Z1726,Z1726⟩,⟨Z2587,Z5661,Z2587,Z2587⟩⟩,⟨⟨Z317,Z3722,(R (R Z7784 u46 46) u110 110),Z317⟩,⟨Z992,Z4494,Z992,Z992⟩,⟨(R u101 Z1901 101),Z5137,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2794,Z5850,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z541 91),Z4086,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1358 u89 89),Z4624,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2141 u44 44),Z5276,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z6905 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z698,Z4218,Z698,Z698⟩,⟨Z1527,Z4919,Z1527,Z1527⟩,⟨Z2401,Z5470,Z2401,Z2401⟩,⟨(R u64 Z3268 64),Z7197,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R (R Z7525 u46 46) u110 110),(R u65 Z68 65)⟩,⟨(R u72 Z823 72),Z4390,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1811,Z5072,Z1811,Z1811⟩,⟨(R u116 Z2674 116),Z5702,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z390 72),Z3792,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u21 Z1053 21),Z4526,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1971 37),Z5171,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2827,Z6723,Z2827,Z2827⟩⟩,⟨⟨(R Z588 u44 44),Z4120,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),Z4660,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2201 108),Z5324,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z6976 u24 24) u46 46) u88 88) u110 110),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨Z1543,Z4949,Z1543,Z1543⟩,⟨Z2430,Z5498,Z2430,Z2430⟩,⟨(R u64 Z3284 64),Z7263,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3603,(R (R (R (R Z7654 u24 24) u46 46) u88 88) u110 110),(R u65 Z125 65)⟩,⟨Z901,Z4424,Z901,Z901⟩,⟨Z1848,Z5095,Z1848,Z1848⟩,⟨(R u116 Z2692 116),Z5742,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z4560,Z1141,Z1141⟩,⟨Z2028,Z5191,Z2028,Z2028⟩,⟨Z2857,Z6796,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z611 108),Z4152,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z4692,Z1447,Z1447⟩,⟨(R u108 Z2263 108),Z5371,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3144 121),Z7051,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z758,Z4288,Z758,Z758⟩,⟨(R u27 Z1566 27),Z4989,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z5572,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3352,(R (R (R (R Z7337 u24 24) u46 46) u88 88) u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R (R Z7425 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z784,Z4328,Z784,Z784⟩,⟨(R (R Z1656 u88 88) u128 128),Z5037,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u116 Z2570 116),Z5616,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3690,(R (R Z7735 u46 46) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z951 27),Z4466,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5121,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨Z501,Z4062,Z501,Z501⟩,⟨(R Z1329 u25 25),Z4600,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u121 Z2093 121),Z5242,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z6857 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z674,Z4192,Z674,Z674⟩,⟨Z1510,Z4904,Z1510,Z1510⟩,⟨(R u101 Z2316 101),Z5432,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3231,Z7173,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,(R (R Z7504 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u72 Z811 72),Z4364,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1755,Z5057,Z1755,Z1755⟩,⟨(R (R Z2616 u52 52) u59 59),Z5669,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3754,(R (R Z7805 u46 46) u110 110),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1013 u52 52),Z4502,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1932 101),Z5143,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2799,Z5857,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z554 91),Z4096,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z4636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z5292,Z2152,Z2152⟩,⟨(R u121 Z2973 121),Z6917,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z703,Z4226,Z703,Z703⟩,⟨Z1531,Z4925,Z1531,Z1531⟩,⟨Z2407,Z5478,Z2407,Z2407⟩,⟨(R u64 Z3272 64),(R (R Z7228 u24 24) u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z88,Z3569,(R (R Z7552 u46 46) u110 110),Z88⟩,⟨(R u21 (R u1 Z842 1) 21),Z4400,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1815,Z5076,Z1815,Z1815⟩,⟨(R u116 Z2679 116),Z5710,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3820,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u21 Z1100 21),Z4534,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1985 101),Z5176,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2834,Z6748,Z2834,Z2834⟩⟩,⟨⟨Z592,Z4128,Z592,Z592⟩,⟨(R u27 Z1403 27),Z4668,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2251 108),Z5328,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,(R (R Z6986 u46 46) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z733,Z4260,Z733,Z733⟩,⟨Z1547,Z4963,Z1547,Z1547⟩,⟨Z2434,Z5506,Z2434,Z2434⟩,⟨Z3321,(R (R Z7280 u46 46) u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R (R (R (R Z7661 u24 24) u46 46) u88 88) u110 110),(R u65 Z130 65)⟩,⟨Z909,Z4432,Z909,Z909⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5100,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2696 116),Z5750,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,⟨(R (R Z1145 u85 85) u88 88),Z4568,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5203,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2862,(R (R Z6819 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,⟨Z1489,Z4702,Z1489,Z1489⟩,⟨(R u108 Z2267 108),Z5380,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3158,Z7072,Z3158,Z3158⟩⟩,⟨⟨Z764,Z4296,Z764,Z764⟩,⟨(R u91 Z1585 91),Z4995,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z5579,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R (R Z7432 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z796,Z4336,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5041,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2578 116),Z5644,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3707,(R (R Z7754 u46 46) u110 110),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4474,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z5127,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2776 u38 38),Z5814,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z508,Z4070,Z508,Z508⟩,⟨Z1345,Z4608,Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5251,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6869 u46 46) u110 110),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z682,Z4200,Z682,Z682⟩,⟨Z1514,Z4908,Z1514,Z1514⟩,⟨(R Z2325 u110 110),Z5451,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7180,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,(R (R Z7510 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z815,Z4372,Z815,Z815⟩,⟨Z1762,Z5062,Z1762,Z1762⟩,⟨(R u116 Z2623 116),Z5688,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u72 Z335 72),Z3776,(R (R Z7840 u46 46) u110 110),(R u72 Z335 72)⟩,⟨(R u116 Z1019 116),Z4510,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1938 101),Z5153,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2803,Z5869,Z2803,Z2803⟩⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,⟨(R u91 Z1388 91),Z4644,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2168 u110 110),Z5300,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2977 121),Z6935,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4236,Z711,Z711⟩,⟨Z1535,Z4930,Z1535,Z1535⟩,⟨Z2416,Z5485,Z2416,Z2416⟩,⟨(R u64 Z3276 64),(R (R Z7236 u24 24) u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R (R (R Z7637 u24 24) u46 46) u88 88) u110 110),(R u1 Z92 1)⟩,⟨(R u65 Z872 65),Z4408,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1822,Z5085,Z1822,Z1822⟩,⟨(R u116 Z2684 116),Z5716,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z3833,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u21 Z1104 21),Z4542,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1995 101),Z5181,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2840,Z6764,Z2840,Z2840⟩⟩,⟨⟨(R u108 Z600 108),Z4136,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),Z4676,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2255 108),Z5347,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3117 57),Z7007,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z747,Z4270,Z747,Z747⟩,⟨Z1552,Z4972,Z1552,Z1552⟩,⟨(R u64 Z2445 64),Z5526,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3327,(R (R Z7295 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3635,(R (R (R (R Z7675 u24 24) u46 46) u88 88) u110 110),(R Z162 u8 8)⟩,⟨Z924,Z4442,Z924,Z924⟩,⟨(R u116 Z1856 116),Z5105,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2700,Z5767,Z2700,Z2700⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨(R u21 Z1162 21),Z4576,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u72 Z2053 72),Z5215,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2888,(R (R Z6826 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z637,Z4168,Z637,Z637⟩,⟨(R (R Z1498 u85 85) u89 89),Z4710,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2271 108),Z5399,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3183 u46 46),(R (R Z7109 u24 24) u88 88),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z770,Z4304,Z770,Z770⟩,⟨(R u91 Z1592 91),Z5000,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2547,Z5588,Z2547,Z2547⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R (R Z7383 u46 46) u110 110),(R u1 Z10 1)⟩,⟨Z775,Z4314,Z775,Z775⟩,⟨(R u64 Z1622 64),Z5010,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2560,Z5593,Z2560,Z2560⟩⟩,⟨⟨(R u72 Z172 72),Z3645,Z7688,(R u72 Z172 72)⟩,⟨Z932,Z4452,Z932,Z932⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5112,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5778,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,⟨(R (R Z1196 u85 85) u88 88),Z4586,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2058,Z5227,Z2058,Z2058⟩,⟨(R u57 Z2916 57),(R (R Z6842 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z4178,Z666,Z666⟩,⟨Z1503,Z4720,Z1503,Z1503⟩,⟨Z2276,Z5406,Z2276,Z2276⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7116 u24 24) u88 88),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7458,(R u65 Z32 65)⟩,⟨(R Z803 u8 8),Z4348,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5049,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2583 116),Z5651,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3718,Z7771,(R u72 Z289 72)⟩,⟨(R u91 Z982 91),Z4488,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z5134,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2788,Z5847,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1355 u89 89),Z4618,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2138 u44 44) u46 46),Z5258,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2950 57),(R (R Z6889 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z694 u46 46),Z4210,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1519,Z4915,Z1519,Z1519⟩,⟨Z2392,Z5462,Z2392,Z2392⟩,⟨(R u64 Z3265 64),(R (R Z7190 u24 24) u88 88),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,Z7519,(R u65 Z65 65)⟩,⟨(R u72 Z820 72),Z4384,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1787,Z5069,Z1787,Z1787⟩,⟨Z2632,Z5696,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z384 72),Z3786,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u116 Z1035 116),Z4520,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1962 37),Z5165,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2813,Z6717,Z2813,Z2813⟩⟩,⟨⟨Z582,Z4114,Z582,Z582⟩,⟨(R u27 Z1396 27),Z4654,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5310,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2982 121),(R (R Z6972 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4246,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1540,Z4939,Z1540,Z1540⟩,⟨Z2427,Z5493,Z2427,Z2427⟩,⟨(R u64 Z3281 64),Z7252,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R Z7649 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z894,Z4418,Z894,Z894⟩,⟨(R (R Z1844 u44 44) u52 52),Z5091,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2689 116),Z5737,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1138,Z4552,Z1138,Z1138⟩,⟨(R u101 Z2000 101),Z5188,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,(R (R Z6781 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z607 108),Z4146,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z4686,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2260 108),Z5361,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3138 121),Z7038,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z754,Z4282,Z754,Z754⟩,⟨(R u27 Z1560 27),Z4985,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2479 108),Z5566,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3339,(R (R Z7333 u24 24) u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R (R Z7405 u46 46) u110 110),(R u65 Z20 65)⟩,⟨Z780,Z4322,Z780,Z780⟩,⟨(R Z1653 u88 88),Z5020,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2565 u52 52),Z5605,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u72 Z186 72),Z3663,(R (R Z7706 u46 46) u110 110),(R u72 Z186 72)⟩,⟨Z936,Z4460,Z936,Z936⟩,⟨(R u37 Z1879 37),Z5116,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),Z5785,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,⟨(R Z1200 u85 85),Z4594,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2074 57),Z5239,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2926 57),Z6851,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,Z4186,Z671,Z671⟩,⟨Z1507,Z4728,Z1507,Z1507⟩,⟨(R u37 Z2296 37),Z5416,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u64 Z3219 64),(R (R Z7139 u46 46) u110 110),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R (R Z7501 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u72 Z808 72),Z4358,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1734 u38 38),Z5054,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2592,Z5662,Z2592,Z2592⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3724,(R (R Z7785 u46 46) u110 110),(R (R Z321 u5 5) u8 8)⟩,⟨Z1003,Z4496,Z1003,Z1003⟩,⟨(R u101 Z1902 101),Z5138,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2795,Z5851,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),Z4626,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5285,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2954 57),Z6907,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z699,Z4220,Z699,Z699⟩,⟨Z1528,Z4921,Z1528,Z1528⟩,⟨Z2403,Z5471,Z2403,Z2403⟩,⟨(R u64 Z3269 64),(R (R Z7203 u24 24) u88 88),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R Z7540 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z826,Z4394,Z826,Z826⟩,⟨Z1812,Z5073,Z1812,Z1812⟩,⟨(R u116 Z2675 116),Z5703,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u72 Z392 72),Z3811,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4528,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5173,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,(R (R Z6725 u46 46) u110 110),Z2829,Z2829⟩⟩,⟨⟨(R Z589 u44 44),Z4122,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1400 27),Z4662,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2203 108),Z5325,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6977 u24 24) u88 88),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z726,Z4254,Z726,Z726⟩,⟨Z1544,Z4950,Z1544,Z1544⟩,⟨Z2431,Z5503,Z2431,Z2431⟩,⟨(R u64 Z3288 64),(R (R Z7266 u46 46) u110 110),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7655 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z905,Z4426,Z905,Z905⟩,⟨(R u108 Z1849 108),Z5096,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2693 116),Z5747,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4562,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2032 u38 38),Z5195,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2858,Z6797,Z2858,Z2858⟩⟩,⟨⟨Z612,Z4154,Z612,Z612⟩,⟨(R Z1470 u25 25),Z4696,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2264 108),Z5372,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3149 121),(R (R Z7056 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z759,Z4290,Z759,Z759⟩,⟨(R u27 Z1570 27),Z4992,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z5574,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,(R (R Z7338 u24 24) u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R (R (R Z7428 u24 24) u46 46) u88 88) u110 110),(R u65 Z24 65)⟩,⟨Z787,Z4330,Z787,Z787⟩,⟨(R (R Z1657 u88 88) u128 128),Z5038,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2571 116),Z5630,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,Z7736,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z954 27),Z4468,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z5122,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2766,Z5798,Z2766,Z2766⟩⟩,⟨⟨Z504,Z4064,Z504,Z504⟩,⟨(R Z1330 u25 25),Z4602,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u121 Z2096 121),Z5244,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z6858,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z676,Z4194,Z676,Z676⟩,⟨Z1511,Z4905,Z1511,Z1511⟩,⟨(R u101 Z2317 101),Z5441,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3237 u59 59),Z7174,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3475,(R (R (R (R Z7506 u24 24) u46 46) u88 88) u110 110),(R u1 Z41 1)⟩,⟨(R u72 Z812 72),Z4366,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1759,Z5059,Z1759,Z1759⟩,⟨(R (R Z2618 u52 52) u59 59),Z5671,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R Z326 u5 5),Z3756,(R (R Z7806 u46 46) u110 110),(R Z326 u5 5)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4504,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1934 101),Z5144,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2800,Z5860,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z4098,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z4638,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2157 108),Z5293,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2974 121),(R (R Z6920 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4228,Z705,Z705⟩,⟨Z1532,Z4927,Z1532,Z1532⟩,⟨Z2411,Z5479,Z2411,Z2411⟩,⟨(R u64 Z3273 64),(R (R Z7230 u24 24) u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R (R Z7554 u46 46) u110 110),(R u1 Z89 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4402,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1817,Z5077,Z1817,Z1817⟩,⟨(R u116 Z2680 116),Z5713,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u72 Z401 72),Z3823,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u21 Z1101 21),Z4536,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1986 101),Z5177,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2837,Z6754,Z2837,Z2837⟩⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,⟨(R u27 Z1404 27),Z4670,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2252 108),Z5337,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),(R (R Z6995 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨Z1548,Z4964,Z1548,Z1548⟩,⟨Z2435,Z5507,Z2435,Z2435⟩,⟨Z3322,(R (R Z7281 u46 46) u110 110),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R Z7662 u24 24) u88 88),Z139⟩,⟨Z914,Z4434,Z914,Z914⟩,⟨(R u108 Z1853 108),Z5101,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2697 116),Z5751,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,⟨(R Z1147 u88 88),Z4570,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2047 72),Z5205,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u64 Z2867 64),(R (R Z6820 u24 24) u88 88),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z624,Z4162,Z624,Z624⟩,⟨(R (R Z1494 u85 85) u89 89),Z4704,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2268 108),Z5381,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u64 Z3160 64),(R (R Z7083 u24 24) u88 88),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z765,Z4298,Z765,Z765⟩,⟨(R u91 Z1586 91),Z4996,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z5581,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3441,(R (R Z7438 u46 46) u110 110),(R u65 Z28 65)⟩,⟨(R Z798 u8 8),Z4340,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5042,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2579 116),Z5647,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3708,(R (R Z7756 u46 46) u110 110),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z4476,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),Z5128,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2777 u38 38),Z5819,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨Z1347,Z4610,Z1347,Z1347⟩,⟨Z2112,Z5252,Z2112,Z2112⟩,⟨Z2946,(R (R Z6871 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z683,Z4202,Z683,Z683⟩,⟨Z1515,Z4909,Z1515,Z1515⟩,⟨Z2382,Z5452,Z2382,Z2382⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7182 u46 46) u110 110),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,Z7512,(R u1 Z45 1)⟩,⟨Z816,Z4374,Z816,Z816⟩,⟨Z1763,Z5065,Z1763,Z1763⟩,⟨(R u116 Z2624 116),Z5689,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z352,Z3780,Z352,Z352⟩,⟨(R u116 Z1025 116),Z4512,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1941 101),Z5155,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,Z5870,Z2804,Z2804⟩⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,⟨(R u91 Z1390 91),Z4646,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z5304,Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R (R Z6940 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,Z4238,Z714,Z714⟩,⟨Z1536,Z4931,Z1536,Z1536⟩,⟨Z2418,Z5487,Z2418,Z2418⟩,⟨(R u64 Z3277 64),Z7239,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R (R Z7640 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4410,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1825,Z5086,Z1825,Z1825⟩,⟨(R u116 Z2685 116),Z5724,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z3835,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u21 Z1105 21),Z4544,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1996 101),Z5183,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2841,(R (R Z6767 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,⟨(R u91 Z1424 91),Z4678,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2256 108),Z5349,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3118 57),(R (R Z7010 u46 46) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4272,Z749,Z749⟩,⟨Z1553,Z4976,Z1553,Z1553⟩,⟨(R u64 Z2455 64),Z5529,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3331,(R (R Z7301 u46 46) u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3639,(R (R (R (R Z7676 u24 24) u46 46) u88 88) u110 110),(R Z163 u8 8)⟩,⟨Z927,Z4444,Z927,Z927⟩,⟨Z1857,Z5106,Z1857,Z1857⟩,⟨(R u37 Z2703 37),Z5770,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,⟨(R u21 Z1164 21),Z4578,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2054,Z5216,Z2054,Z2054⟩,⟨(R u116 Z2891 116),(R (R Z6827 u24 24) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z640 u5 5),Z4170,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1499 u85 85) u89 89),Z4712,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2272 108),Z5400,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3193,(R (R Z7110 u24 24) u88 88),Z3193,Z3193⟩⟩,⟨⟨Z771,Z4306,Z771,Z771⟩,⟨(R u91 Z1596 91),Z5002,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,Z5589,Z2548,Z2548⟩,⟨Z3382,(R (R Z7364 u46 46) u110 110),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33825 ok33825)
