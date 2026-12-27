import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31151 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178813) (lf 108864268189756) (lf 155655)) (node (lf 18144022470681) (lf 9298167911833444024360) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 7231763262812585050120) (lf 12819325103) (lf 12819325103)) (node (lf 8121032805) (lf 130851414065166) (lf 8121032805) (lf 8121032805))) (node (node (lf 147337511018506) (lf 3424633) (lf 14898937936) (lf 147337511018506)) (node (lf 8486285992611741450374) (lf 1112473779751305228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 8781532959386884407304) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007267) (lf 14765162516) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957885309074) (lf 13423370284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 10737836064) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 76971182948364) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711438235534573628) (lf 792721498568949792) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 18143888236557) (lf 1008901983707070510) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1112516664597741638) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 7231817309306648477710) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1157563659344150720) (lf 12616957988) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 108864805060676) (lf 9463472261)) (node (lf 106113677910161) (lf 1008923970718318636) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421873) (lf 8559955857719852957704) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117020815994978472) (lf 8559982885914686996500) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 783713206245908614) (lf 107213659177000) (lf 127558247841886) (lf 783713206245908614)) (node (lf 101716705222793) (lf 720654009127665678) (lf 101716705222793) (lf 101716705222793)) (node (lf 119860593524930) (lf 127552476479496) (lf 119860593524930) (lf 119860593524930)) (node (lf 7852564565) (lf 9445453626350655242266) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 417828) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 7231970441589584003104) (lf 16980549821) (lf 16980549821))) (node (node (lf 103914386186381) (lf 5829873772398985314328) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845873339) (lf 130849266335795) (lf 16845873339) (lf 16845873339)) (node (lf 140752589652128) (lf 8781370833098833657870) (lf 140752589652128) (lf 140752589652128)) (node (lf 3244301) (lf 130849266335780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 140750642741316) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 9372063005305799114848) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595545760) (lf 720650712538939400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438324271) (lf 81369229459476) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792713258540826760) (lf 878300893584719896) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538393350157) (lf 1153057303823384590) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 639588118269378572) (lf 6375989263) (lf 6375989263)) (node (lf 974951) (lf 103364428267546) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 1035953271707844708) (lf 88520954929289) (lf 88520954929289)) (node (lf 974905) (lf 16577331248) (lf 974905) (lf 974905)) (node (lf 139103322218709) (lf 14765096972) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099733975230) (lf 8560181050895361425440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 1144000075715149852) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 127558113747048) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 8560081961807954444302) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 7305793455477668479024) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3408231) (lf 14765572166) (lf 110512261111941)) (node (lf 10773348927599102173218) (lf 846775145363636232) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172896167502018) (lf 792708306576998408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8657903665) (lf 8560136008302017871892) (lf 8657903665) (lf 8657903665))) (node (node (lf 15944596496403) (lf 1026927927893983260) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745419407) (lf 135804451242010) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 9445426597056309575692) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 120956614475802) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590831888008332066826) (lf 1144000076923781148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 1112516663926652988) (lf 1564839) (lf 1564839)) (node (lf 52232909938719) (lf 5903624714399380570126) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889394241) (lf 1153042461624369184) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 105014166282383) (lf 1008893184392396830) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 5682227753418909384712) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777063) (lf 9445615749340171108366) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408169) (lf 1071953475720052784) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 9518817198302440800262) (lf 3350935) (lf 8781541995173441486908) (lf 9518817198302440800262)) (node (lf 53328528777241) (lf 864786790262095916) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 8190993954647226564616) (lf 17114325167) (lf 17114325167)) (node (lf 13282196222757368004648) (lf 1071977667123593230) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112159850864772) (lf 3187075) (lf 122060555403344) (lf 112159850864772)) (node (lf 26940786663433) (lf 135799081926668) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325832) (lf 990900778800037896) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023635) (lf 140747421515796) (lf 2023635) (lf 2023635))) (node (node (lf 1677910035) (lf 139651063988268) (lf 1677910035) (lf 1677910035)) (node (lf 106114751733905) (lf 1112516662047604768) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641372183) (lf 1152998479011020812) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224768221) (lf 10737713184) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 33537051025421) (lf 1135009370343440442) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 1466448) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 990876589946519566) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 107757508788260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 8781541999571487998020) (lf 13221601413)) (node (lf 106113677893777) (lf 1144050653250650156) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744817) (lf 6936669400828223897608) (lf 141300197744817) (lf 141300197744817)) (node (lf 2064612) (lf 6936696429023057936404) (lf 2064612) (lf 2064612))) (node (node (lf 927837191354310790) (lf 107214867136570) (lf 140753058660456) (lf 927837191354310790)) (node (lf 828759099802173576) (lf 135799215783950) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1810637) (lf 1044956068956667912) (lf 1810637) (lf 1810637)) (node (lf 16712114405) (lf 10335059994) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619768341) (lf 117661167542358) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 14764924964) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 9445615748240659480588) (lf 14832853203) (lf 14832853203)) (node (lf 2089087) (lf 8560136014899087638560) (lf 2089087) (lf 2089087))) (node (node (lf 103914654638229) (lf 1143997876691894296) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 140754065293392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 891790796242845710) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 15570108452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3162463) (lf 1153042464040288324) (lf 11208351879)) (node (lf 1368227) (lf 12013461540) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8560009900915381501960) (lf 565315) (lf 565315)) (node (lf 139654017630414) (lf 1071938082556903444) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 9932529684) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 8781289767206029213708) (lf 13893165199) (lf 13893165199)) (node (lf 2023655) (lf 7305793443383040573466) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 711652313672171544) (lf 101715631349897) (lf 101715631349897)) (node (lf 319511) (lf 1044931877552939056) (lf 319511) (lf 319511)) (node (lf 9298167940976811344076) (lf 140746884644876) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841401) (lf 999887084515360800) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165847) (lf 9150395794262824747036) (lf 52229017165847) (lf 52229017165847)) (node (lf 95509714830349899919622172) (lf 140752253354035) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099005867797004484) (lf 103363622961166) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 140750776959046) (lf 110512261243017)) (node (lf 3154452519) (lf 98415418146824) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 8560081958509419560968) (lf 1630279) (lf 1630279)) (node (lf 1657395038999347248) (lf 107762072190996) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 46731190542357) (lf 107212987269150) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 98417028399136) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 7231844329804901122060) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1153006175592775706) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008792731) (lf 1116979578671136798) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 13154803780) (lf 2023591) (lf 2023591)) (node (lf 123710025195679) (lf 7231790287708884205582) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304359002361) (lf 8781695102167609573408) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014032031887) (lf 810740295393443880) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135011022429913244) (lf 7231754255613330292744) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9076870068535266394310) (lf 8191246159524894654478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 130853695766576) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 127555966140476) (lf 1597573)) (node (lf 10625756967207516225560) (lf 1035926877187244076) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 5682263782215928414216) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608430249) (lf 9445732842930482954254) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 1044957166320730192) (lf 9961448981879698046982)) (node (lf 31338833158153) (lf 1112511163147206668) (lf 31338833158153) (lf 31338833158153)) (node (lf 745539) (lf 9127460872) (lf 745539) (lf 745539)) (node (lf 2056371) (lf 1153042460819062804) (lf 2056371) (lf 2056371))) (node (node (lf 5838659603) (lf 109964250480692) (lf 5838659603) (lf 5838659603)) (node (lf 105564995960976) (lf 103358119960612) (lf 105564995960976) (lf 105564995960976)) (node (lf 122609976631447) (lf 8560081960708442816524) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067049149) (lf 1071944679626670112) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537050976269) (lf 138551888052348) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622825) (lf 14765416528) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 6493974567954688507918) (lf 141302345490653) (lf 141302345490653)) (node (lf 3383707) (lf 108857020432420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 999906875724660804) (lf 1543577607)) (node (lf 123705863905425) (lf 1008916279774150708) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197728433) (lf 990876589543866376) (lf 141300197728433) (lf 141300197728433)) (node (lf 1957999) (lf 990879888884105236) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 117660831580246) (lf 1153043565162528862) (lf 88520417992841)) (node (lf 1044936280432255112) (lf 9529876494) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436465223) (lf 8781650052977196253192) (lf 5436465223) (lf 5436465223)) (node (lf 16980549845) (lf 7231916395095520575514) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759285257) (lf 136352865214584) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 140746078707748) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 8560181039900245147660) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 990899680899006496) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121508719763613) (lf 900812294920142876) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 16577708126) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1071934784022020110) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 127558113624100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3440993) (lf 9445777908613570691140) (lf 1122313)) (node (lf 55528088969251) (lf 806221308240166920) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 882780298319003656) (lf 1630403) (lf 1630403)) (node (lf 1144045712428351662) (lf 792714903646765076) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 82814444134824463330082835) (lf 878297595318222876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 84665818185754) (lf 12819243183) (lf 12819243183)) (node (lf 1071978770998018190) (lf 990873291277369356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950943288) (lf 8560172040397571784730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828746454143238280) (lf 756690508969213980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 12616958003) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 1153042460282191884) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808609) (lf 14765260832) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52228882882575) (lf 9371954881531346681884) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 1071984262045827123) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029808136231) (lf 8781496933888400261134) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211553) (lf 108863462883376) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7379454317793297612932) (lf 3441009) (lf 1153042464174506054) (lf 7379454317793297612932)) (node (lf 11745435815) (lf 16577003528) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 990895281241817096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 958515) (lf 891794095449096212) (lf 958515) (lf 958515))) (node (node (lf 10182981046451145187346) (lf 1144021518340046878) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288719405) (lf 846775146974248992) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785941) (lf 990879888347234316) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 130852219371546) (lf 16980599003) (lf 16980599003))) (node (node (lf 120409073901723) (lf 783718703803252776) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 1112519962998456388) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 990873291411587086) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224751841) (lf 891809487940616228) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 122608365592719) (lf 900818892795314216) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 990868892962357256) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 120955809169422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 1071977669405294640) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1044956072446328892) (lf 1335443)) (node (lf 106113677910173) (lf 1135009369000722476) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 6936642379230459625480) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835670185) (lf 693635708891643924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723245044522893318) (lf 3506559) (lf 14899970142) (lf 81605370723245044522893318)) (node (lf 89464347826477860678582280) (lf 666610813599121422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794253) (lf 1071931485487497224) (lf 1794253) (lf 1794253)) (node (lf 8389599349) (lf 87971265249306) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 1144021520219095098) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 108856349188132) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 990895281510252556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050845) (lf 96767761055776) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506840682651) (lf 1117015862554853472) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 122057803939920) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589668572) (lf 87970459942926) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 655396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 14765555780) (lf 2617368583)) (node (lf 8264866511433774596240) (lf 1008916280579457088) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197695649) (lf 9445426594857286320136) (lf 141300197695649) (lf 141300197695649)) (node (lf 8523735143) (lf 9445453623052120358932) (lf 8523735143) (lf 8523735143))) (node (node (lf 97316510998665) (lf 136352529252472) (lf 9445777922907221852254) (lf 97316510998665)) (node (lf 1523874) (lf 135804451143694) (lf 1523874) (lf 1523874)) (node (lf 6375989319) (lf 5903597691702104670220) (lf 6375989319) (lf 6375989319)) (node (lf 16443416757) (lf 990888685379911706) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 1008923977362178134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424759956) (lf 1112497971423395888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 999876089399083020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 9445615759235775758368) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121508719730829) (lf 783712100156801052) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 16577839214) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604255219359170596) (lf 792711605111881742) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227925) (lf 1153052355081388068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972293469052934) (lf 3391845) (lf 999907975236288582) (lf 1188972293469052934)) (node (lf 55528894308389) (lf 74770213535752) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221260487139394) (lf 120955406155784) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8657952849) (lf 8781442893991406600212) (lf 8657952849) (lf 8657952849))) (node (node (lf 10403111059) (lf 109964250284060) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221927) (lf 84667764465690) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107619411) (lf 7231817308207136849932) (lf 6107619411) (lf 6107619411)) (node (lf 141303956283625) (lf 108861986488346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 17044376608787) (lf 109961632940060) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023609) (lf 120958896013363) (lf 2023609) (lf 2023609)) (node (lf 53332690034719) (lf 8781695091172493295628) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658067577) (lf 140748226822176) (lf 8658067577) (lf 8658067577))) (node (node (lf 105014166282395) (lf 783713199668428830) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 1153052355081388083) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214782563297027211302) (lf 990899679691046926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 11811815472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122891) (lf 3506547) (lf 8781695123058330501190) (lf 122891)) (node (lf 15503515811) (lf 1071931485487259656) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 882780299124572168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 9932767252) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 1116999921246863400) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605737) (lf 87966299349024) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 9445453618654073847820) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 8560289133987883630618) (lf 16846119099) (lf 16846119099))) (node (node (lf 981886983818403986) (lf 1008898685172187176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 120959567183923) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 9445399576558056931342) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1157564759124410592) (lf 999895880608120868) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8191210140627843104910) (lf 9371810772940340330536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 5682236760618164142088) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 1152999578523009038) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408183) (lf 107764756545596) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286727) (lf 3195197) (lf 990900782289698876) (lf 286727)) (node (lf 53328528793629) (lf 9371954888128416448552) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 639585919246123016) (lf 12819325087) (lf 12819325087)) (node (lf 7047258153) (lf 140747018862606) (lf 7047258153) (lf 7047258153))) (node (node (lf 1206988891270258698) (lf 3449251) (lf 15570108496) (lf 1206988891270258698)) (node (lf 1384489) (lf 806232303625043980) (lf 1384489) (lf 1384489)) (node (lf 127556839325892) (lf 9445615746041636225032) (lf 127556839325892) (lf 127556839325892)) (node (lf 2007251) (lf 122055723565076) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 116561319460908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 120957016891424) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 9395535884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436586065756220) (lf 846764694902702112) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537319477275) (lf 109963243552820) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1071965570347876403) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 7305604285601620901902) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162371) (lf 120958896013348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 990900782826569796) (lf 10000343173)) (node (lf 123705863954577) (lf 1144031961552699436) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421857) (lf 8781316786604770230280) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449960547) (lf 8781343814799604269076) (lf 7449960547) (lf 7449960547))) (node (node (lf 927828394321764486) (lf 13087408172) (lf 130856782774366) (lf 927828394321764486)) (node (lf 128105521225897) (lf 1112477078420455438) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738501) (lf 130851011411976) (lf 14832738501) (lf 14832738501)) (node (lf 7852564533) (lf 792718200034066458) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 1116999922857476160) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 2023460) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 990899679556829196) (lf 8255168603) (lf 8255168603)) (node (lf 139104664395965) (lf 7305757417884556427296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 6641530511643681980440) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 130853897093200) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 9445453619753585475598) (lf 6913040483) (lf 6913040483)) (node (lf 3260685) (lf 140746078945316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 999920076709412932) (lf 11208302727)) (node (lf 1335331) (lf 135799215906830) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 87970057289736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438291503) (lf 9932406804) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792721505079378060) (lf 878307490654584856) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 33538124849165) (lf 1112477078823108628) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 78074720927756) (lf 7449731087) (lf 7449731087)) (node (lf 974935) (lf 990895282449776666) (lf 974935) (lf 974935))) (node (node (lf 88520954912905) (lf 1117018065000661092) (lf 88520954912905) (lf 88520954912905)) (node (lf 417831) (lf 120958090633264) (lf 417831) (lf 417831)) (node (lf 123709890928797) (lf 122055186694156) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445881518900173848766) (lf 9445624766435030515744) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 18144022454287) (lf 6641611578635998052380) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 135805257089128) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 8781442890692871716878) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 882802289357127728) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 122059079008326) (lf 92919001391241)) (node (lf 10773348927599370608674) (lf 1112492471180820488) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7822338331541218279556) (lf 96766150443016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047094321) (lf 8781496937186935144468) (lf 7047094321) (lf 7047094321))) (node (node (lf 46730922074131) (lf 1035935127148740636) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226767) (lf 1112511164086730778) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 720652908609404940) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933496) (lf 999883785980477466) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590957989897477251082) (lf 86871082631198) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 1071960072789655603) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 666610812592488462) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034785) (lf 8560289137286418513952) (lf 8658034785) (lf 8658034785))) (node (node (lf 122606352326799) (lf 1144001175226777630) (lf 122606352326799) (lf 122606352326799)) (node (lf 864795044787683484) (lf 5903588682303826657288) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 128108608413863) (lf 891790796914212878) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457321) (lf 14765391920) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 12617121852) (lf 1106053)) (node (lf 53330676293657) (lf 837768490630152236) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8559928836122088685576) (lf 17114325151) (lf 17114325151)) (node (lf 128108608659657) (lf 1153042460416409614) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112160656195725) (lf 3219847) (lf 127558113624144) (lf 112160656195725)) (node (lf 31339370061861) (lf 9396215820) (lf 31339370061861) (lf 31339370061861)) (node (lf 127556839309448) (lf 8191246156226359771144) (lf 127556839309448) (lf 127556839309448)) (node (lf 2023603) (lf 999920073488187412) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 109964250431534) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912512144) (lf 1071944679626792992) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12618104422856248672278) (lf 7305703363693911605260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224768189) (lf 120957016768544) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 18143888187405) (lf 109964048859200) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 974928) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 8559982882616152113166) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326211) (lf 13153894436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 9445624786226239815748) (lf 13221666949)) (node (lf 123705863938193) (lf 1144052852273938476) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744801) (lf 7305604282303086018568) (lf 141300197744801) (lf 141300197744801)) (node (lf 1867980) (lf 7231844334202947633172) (lf 1867980) (lf 1867980))) (node (node (lf 79724190736521) (lf 107215269789760) (lf 140753461313646) (lf 79724190736521)) (node (lf 1044936280432255142) (lf 846754799298174990) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832738445) (lf 1071977666720940040) (lf 14832738445) (lf 14832738445)) (node (lf 16712114389) (lf 120956614115354) (lf 16712114389) (lf 16712114389))) (node (node (lf 18143619768329) (lf 123158725681248) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 16577691684) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846135515) (lf 891789697402585100) (lf 16846135515) (lf 16846135515)) (node (lf 70927023726687) (lf 8781496943784004911136) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506840682645) (lf 9371954879332323426328) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548349) (lf 1802291) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 78070694576142) (lf 15369789603) (lf 15369789603)) (node (lf 3211535) (lf 15972810788) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3211615) (lf 8560289157077627813956) (lf 13355835527)) (node (lf 1859747) (lf 16576544819) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 8781370829800298774536) (lf 581699) (lf 581699)) (node (lf 139654017630382) (lf 1153002877057531924) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 11142112670088899641358) (lf 120956211585044) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040845519) (lf 9445372553860781031436) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 882790194729222170) (lf 2023639) (lf 2023639))) (node (node (lf 6789122479188201341064) (lf 864774701003046936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 974887) (lf 1112516663121346608) (lf 974887) (lf 974887)) (node (lf 8265136760400524181660) (lf 999920072951316492) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658083965) (lf 1044923081460154400) (lf 8658083965) (lf 8658083965))) (node (node (lf 52229017165839) (lf 9297969746852769595420) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714816837451367415836) (lf 1112516666208354398) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 990895281644470286) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 8560172052492199690288) (lf 3195163) (lf 3195163)))) (node (node (node (lf 6198790635083801870468) (lf 3309929) (lf 999920076843630662) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 135798813491208) (lf 6912548903) (lf 6912548903)) (node (lf 12027664488512300269574) (lf 8781442887394336833544) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1007733) (lf 990899680093700116) (lf 1007733) (lf 1007733))) (node (node (lf 46732801155093) (lf 109964250300446) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 135800423743520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 7305631306099873546252) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833451) (lf 14765211674) (lf 8523833451) (lf 8523833451))) (node (node (lf 120407194837147) (lf 1134993977180651550) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023575) (lf 16577495108) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 7305577264003856629774) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304359002337) (lf 9445777888822361391136) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122606218076303) (lf 109962437427240) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135012671898681500) (lf 7305541231908302716936) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9076870068535266394278) (lf 8560181040999756775438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 140749300564016) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 130854501072956) (lf 1204359)) (node (lf 10625756967207516209176) (lf 1135006070465789996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862583857) (lf 5903624711100845686792) (lf 70922862583857) (lf 70922862583857)) (node (lf 136904835899593) (lf 8781695092272004923406) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 1071978764487606352) (lf 9961593097067773902854)) (node (lf 57727112224777) (lf 1112516660705427468) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063621130) (lf 120955406516232) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1859795) (lf 8781650059574266019860) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 954870335466537012) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912512144) (lf 103366105989156) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 118211661586583) (lf 8781442889593360089100) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050869) (lf 1153009474127298592) (lf 17249050869) (lf 17249050869))) (node (node (lf 88521223397525) (lf 1008923973939626070) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 14764925008) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 6936696425724523053070) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178761) (lf 13288128548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 1044942872669454404) (lf 2617319431)) (node (lf 123708011454617) (lf 1035937877538422836) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 8191047997842755108872) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449960551) (lf 8191075026037589147668) (lf 7449960551) (lf 7449960551))) (node (node (lf 97316511015049) (lf 123158389719136) (lf 1071984269427851368) (lf 97316511015049)) (node (lf 12483674274) (lf 16577052686) (lf 12483674274) (lf 12483674274)) (node (lf 6376005711) (lf 9445732839631948070920) (lf 6376005711) (lf 6376005711)) (node (lf 16980549813) (lf 7305703371390492999706) (lf 16980549813) (lf 16980549813))) (node (node (lf 31338296188937) (lf 138551888470140) (lf 31338296188937) (lf 31338296188937)) (node (lf 134702859460757) (lf 140749501890596) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070875) (lf 9445624755439914237964) (lf 14967070875) (lf 14967070875)) (node (lf 141304358985951) (lf 8191237162221244547104) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 103914386137229) (lf 8412471988117571960860) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504365) (lf 15570231400) (lf 33539064504365) (lf 33539064504365)) (node (lf 55531981545509) (lf 1152999578522648590) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424531) (lf 130856648556580) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1188972293469052934) (lf 3473761) (lf 9445804930211334963268) (lf 1188972293469052934)) (node (lf 55528357404707) (lf 1112466082901360648) (lf 55528357404707) (lf 55528357404707)) (node (lf 1728707) (lf 891787497707962376) (lf 1728707) (lf 1728707)) (node (lf 8657952873) (lf 96766955749396) (lf 8657952873) (lf 8657952873))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 11879702671) (lf 846761396367941658) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580942) (lf 8191020978444014092300) (lf 184724396580942) (lf 184724396580942)) (node (lf 13872528070710259515448) (lf 8781532969282489057306) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828750302635278472) (lf 85771571003420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 12617932860) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 8560289126291302236172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023808577) (lf 122056528871456) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52231030431759) (lf 8486529180390187106332) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 1071984266676387944) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563847118798918) (lf 7305793436785970806798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 990900781484392496) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379454317793767399558) (lf 3457393) (lf 8560289158177139441734) (lf 7379454317793767399558)) (node (lf 11342766215) (lf 120955406278664) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 8191201120230085984264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974947) (lf 108861583835156) (lf 974947) (lf 974947))) (node (node (lf 10182981059645553156114) (lf 109964250382376) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737416622121) (lf 1112492472791433248) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 8191075021639542636556) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 999920073890840602) (lf 16980598971) (lf 16980598971))) (node (node (lf 837756402579759250) (lf 810740301567524904) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 1153057307447263300) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 8191020979543525720078) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224751809) (lf 96762392346660) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 7010483411371519295630) (lf 8264979106917989695528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 8190984947447971807240) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 999877188910710798) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 8560289146082511536176) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 1071977670210601020) (lf 1597587)) (node (lf 88521357598865) (lf 1144016568389681196) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862469153) (lf 666607517010395144) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117020816129425576) (lf 693635711844433940) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87420906365063) (lf 107212585435160) (lf 15571058792) (lf 87420906365063)) (node (lf 97318121824393) (lf 806225706689396750) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 1152996279988125704) (lf 1695939) (lf 1695939)) (node (lf 8121131109) (lf 990879889286758426) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 109964250579008) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 5369126948) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 8560136003903971360780) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050813) (lf 990888685782564896) (lf 17249050813) (lf 17249050813))) (node (node (lf 86322065875085) (lf 1144037460319125600) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819341499) (lf 127550328799283) (lf 12819341499) (lf 12819341499)) (node (lf 123709958095008) (lf 990879888481452046) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 14764605476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 122058944790596) (lf 4764852231)) (node (lf 8265006124671624773784) (lf 9371954901322555981888) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 720650709586149384) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927727) (lf 792714901499183124) (lf 7449927727) (lf 7449927727))) (node (node (lf 97317584773261) (lf 138551552508028) (lf 9445804944504986124382) (lf 97317584773261)) (node (lf 12483674274) (lf 1112516660839645198) (lf 12483674274) (lf 12483674274)) (node (lf 7449731143) (lf 639588115316588556) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8191147086930162090010) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598984) (lf 1144031966183538774) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476296319124) (lf 96762392371248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890977949) (lf 1044912086343876620) (lf 123709890977949) (lf 123709890977949)) (node (lf 140203773386943) (lf 891800692518862880) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615939732) (lf 810733698323677212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 17181335680) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241507) (lf 96766553096206) (lf 15638241507) (lf 15638241507)) (node (lf 3277077) (lf 7231970450385677025328) (lf 3277077) (lf 3277077)))) (node (node (node (lf 145138219417609) (lf 3424613) (lf 1044943972181082182) (lf 145138219417609)) (node (lf 55528894341157) (lf 98415417786376) (lf 55528894341157) (lf 55528894341157)) (node (lf 178126521409602) (lf 1071931485487136776) (lf 178126521409602) (lf 178126521409602)) (node (lf 8657952817) (lf 7305757411287486660628) (lf 8657952817) (lf 8657952817))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 84670381948954) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 990876589812301836) (lf 14430150867) (lf 14430150867)) (node (lf 141303956185273) (lf 990900780007997466) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 32437673631771) (lf 1008892088102420508) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 135804451520572) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 9445777877827245113356) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590881) (lf 999920074293493792) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326811) (lf 810734797835304990) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138589) (lf 1153057310265835630) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777123) (lf 8191237152325639897102) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227941) (lf 120958090870832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 221195) (lf 3252619) (lf 9445777909713082318918) (lf 221195)) (node (lf 11745419399) (lf 1153019920025387016) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (node (lf 111830139851395718072385586) (lf 120956211822612) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136316053) (lf 107214463729708) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 98417028759584) (lf 3288703017) (lf 3288703017)) (node (lf 134704470204565) (lf 792710503452672012) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052860663316666) (lf 8781650062872800903194) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 981886983952621714) (lf 98965710602284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825541145) (lf 135804451602502) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 693632410356760590) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1157564759124410560) (lf 1071953475719790628) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140627843072142) (lf 1035937876733116456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 5903597689503081414664) (lf 12953575599) (lf 12953575599)) (node (lf 8121032807) (lf 14765113358) (lf 8121032807) (lf 8121032807)) (node (lf 3424567) (lf 990899682778054716) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286739) (lf 3277117) (lf 8191246184813662093372) (lf 286739)) (node (lf 35736342749209) (lf 9298275998224501112872) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 78074452492296) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 999920073085534222) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85771571798148) (lf 3506553) (lf 15972810832) (lf 85771571798148)) (node (lf 26940786663461) (lf 1112477078286237708) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514207752328) (lf 891787498379329544) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056439) (lf 127553281785876) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 117660831105068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524493969) (lf 135804451291168) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098999269653250196) (lf 999876089398722572) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711438235534524476) (lf 882793492458536992) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 15944730714125) (lf 1008908580776837178) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1112519963132674118) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 693632413309550606) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 1044938474622779428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 8191246189211708604484) (lf 13221568645)) (node (lf 88521223381137) (lf 1117015860944044076) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744829) (lf 9445399573259522048008) (lf 141300197744829) (lf 141300197744829)) (node (lf 8255299691) (lf 720657306655916052) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837190414786694) (lf 107214061830190) (lf 140752387571806) (lf 927837190414786694)) (node (lf 128104984289417) (lf 78068748419086) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679557) (lf 140746616209416) (lf 1679557) (lf 1679557)) (node (lf 7852433461) (lf 846761396367818778) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 14764367908) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 8191237151226128269324) (lf 6376087579) (lf 6376087579)) (node (lf 16980353213) (lf 103364830920736) (lf 16980353213) (lf 16980353213))) (node (node (lf 121508719730843) (lf 756688303235072024) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325083) (lf 140746078945331) (lf 12819325083) (lf 12819325083)) (node (lf 6778806307) (lf 792711602964299790) (lf 6778806307) (lf 6778806307)) (node (lf 3293453) (lf 1802276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 1044956072983199812) (lf 13355786375)) (node (lf 2617548835) (lf 135800423866400) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 990879888078798856) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 120956211462164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 792721505079378056) (lf 109964250251288) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1351112876781576228) (lf 846758097833058324) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 14966972615) (lf 8190993956846249820172) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 8560136011600552755226) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349909) (lf 1117019164512288870) (lf 101715631349909) (lf 101715631349909)) (node (lf 417815) (lf 135804451422256) (lf 417815) (lf 417815)) (node (lf 139103322218653) (lf 127552744914956) (lf 139103322218653) (lf 139103322218653)) (node (lf 9408965512754617893054) (lf 10738073632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52229017165851) (lf 7084360458003596869660) (lf 52229017165851) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 130856648556595) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705812644037) (lf 7231970431693979353102) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490073) (lf 107763951239216) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3457383) (lf 127556637229126) (lf 110511187435657)) (node (lf 10773348927599370633253) (lf 1112496869227397128) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8412634141899923931268) (lf 990888684171952136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8657707057) (lf 7305793440084505690132) (lf 8657707057) (lf 8657707057))) (node (node (lf 46731190509587) (lf 1116999920441557020) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452239) (lf 1044919782925033498) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 6493974566855176880140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 1044919782925271066) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 963857191340261406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 1112519962461585468) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 6493920524759159963662) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658034753) (lf 8781650066171335786528) (lf 8658034753) (lf 8658034753))) (node (node (lf 122608365609119) (lf 8265006123018195828766) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 6493884492663606050824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 108861181181966) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391789) (lf 122057602613296) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 14765490236) (lf 1204357)) (node (lf 10625756950164884652056) (lf 864790088797028396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 8781289765007005958152) (lf 1581121) (lf 1581121)) (node (lf 128108608659625) (lf 8560289127390813863950) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112160656171140) (lf 3391869) (lf 130856648556624) (lf 112160656171140)) (node (lf 26940786647049) (lf 16577036300) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 8781541966586139164680) (lf 745551) (lf 745551)) (node (lf 2056419) (lf 1044956069761974292) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 878304193998700596) (lf 5838675991) (lf 5838675991)) (node (lf 105564995961000) (lf 1112519960582537248) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 792710505600253964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599005) (lf 999887084515000352) (lf 16980599005) (lf 16980599005))) (node (node (lf 33537319477269) (lf 1008911879311720512) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 2023504) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 8781343811501069385742) (lf 70925010214945) (lf 70925010214945)) (node (lf 3514795) (lf 120959432949796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3260747) (lf 13153992772) (lf 1105927)) (node (lf 123708011454621) (lf 9371954891426951331886) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 693629114774667272) (lf 106115557171377) (lf 106115557171377)) (node (lf 2064588) (lf 720657309608706068) (lf 2064588) (lf 2064588))) (node (node (lf 88520417992845) (lf 13423370384) (lf 1044957174105440350) (lf 88520417992845)) (node (lf 1044931881915957384) (lf 846775145766289422) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679501) (lf 1153042460013756424) (lf 1679501) (lf 1679501)) (node (lf 16712114357) (lf 999883785980117018) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143619751945) (lf 125357748936804) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025198314593337380) (lf 127550328561700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 108861046964236) (lf 14832853147) (lf 14832853147)) (node (lf 115457138711704186634747966) (lf 882793493264105504) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914654638221) (lf 9371657643955939688476) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 2023644) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 9529753614) (lf 15504007331) (lf 15504007331)) (node (lf 3244303) (lf 17180917796) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8781650085962545086532) (lf 13355901063)) (node (lf 24741763391523) (lf 2023475) (lf 24741763391523) (lf 24741763391523)) (node (lf 811075) (lf 9445453616455050592264) (lf 811075) (lf 811075)) (node (lf 131407076245678) (lf 7231916391796985692180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 878294296783290396) (lf 1812111379) (lf 1812111379)) (node (lf 11142328850567662002214) (lf 1112519959777230868) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 666609716033650700) (lf 14966972559) (lf 14966972559)) (node (lf 2039929) (lf 107762474844186) (lf 2039929) (lf 2039929))) (node (node (lf 720660063086346376) (lf 109961364504600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 974871) (lf 1112519961656279088) (lf 974871) (lf 974871)) (node (lf 9298167940976811344028) (lf 1044956069225103372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841345) (lf 1071944679627030560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52231030448159) (lf 9371756723147742019612) (lf 52231030448159) (lf 52231030448159)) (node (lf 95509714830349899516968988) (lf 1112519964743286878) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029942616135) (lf 8191201123528620867598) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 8781532981377116962864) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379382255801213173892) (lf 3342697) (lf 1044956073117417542) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 9127223304) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 7231970428395444469768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958563) (lf 8781532965983954173972) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 963877533244899358) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1112485875721568288) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 720652911562194956) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8523833403) (lf 122056126218266) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073885339) (lf 1144001176435408926) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361316282518) (lf 135804451586116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 666610815545278478) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304359002305) (lf 9445804910420125663264) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122608365592731) (lf 1008898681950535720) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 630578719991365640) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 9445624756539425865742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 999920075367235632) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 140750105870396) (lf 1335431)) (node (lf 88521357631641) (lf 1144013269854748716) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221944865) (lf 666607514057605128) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899561) (lf 9445777878926756741134) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105863866925062) (lf 3383707) (lf 1153043558988234832) (lf 9961593105863866925062)) (node (lf 57727649128457) (lf 1112519959240359948) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695949) (lf 999873890375827464) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 9445732846229017837588) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 878307492936286266) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105564995911824) (lf 103362079457316) (lf 105564995911824) (lf 105564995911824)) (node (lf 122609976533143) (lf 7231970430594467725324) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719069) (lf 7231916398394055458848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223397517) (lf 1144031962760986710) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 16577691728) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 7231844330904412749838) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211529) (lf 120959567183908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 1071964470836330564) (lf 4764803079)) (node (lf 123708011454609) (lf 9371954894725486215220) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 8559982879317617229832) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735147) (lf 8560009907512451268628) (lf 8523735147) (lf 8523735147))) (node (node (lf 97317584773263) (lf 125357412974692) (lf 1153049062720667752) (lf 97317584773263)) (node (lf 1425570) (lf 120955808931854) (lf 1425570) (lf 1425570)) (node (lf 7449747535) (lf 9445777875628221857800) (lf 7449747535) (lf 7449747535)) (node (lf 16443547861) (lf 792718202181648410) (lf 16443547861) (lf 16443547861))) (node (node (lf 84626873552489231146975240) (lf 139651400097918) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846777897163571348) (lf 140754065293348) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569883) (lf 9395896332) (lf 14698569883) (lf 14698569883)) (node (lf 141304358887647) (lf 8560172043696106668064) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 121506572181645) (lf 8486258964412544385052) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860085) (lf 16577790056) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 7231916388498450808846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522835) (lf 140752253354020) (lf 3522835) (lf 3522835)))) (node (node (node (lf 145137145552902) (lf 3514795) (lf 13288210502) (lf 145137145552902)) (node (lf 29140078370853) (lf 720650710592782344) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 74772159692808) (lf 1859779) (lf 1859779)) (node (lf 7449944145) (lf 990888684977258516) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 846775146571595802) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164280) (lf 9445615755937240875034) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302635262088) (lf 783712106733486108) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 12617441340) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 8781650055176219508748) (lf 1826911) (lf 1826911)) (node (lf 8658083937) (lf 127554087092256) (lf 8658083937) (lf 8658083937))) (node (node (lf 88521357615255) (lf 9150611967044938924060) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 1112519965414375528) (lf 103916399665309) (lf 103916399665309)) (node (lf 108203214782563847118798886) (lf 882783597659455502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 8191246178216592326704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7379454317793767399556) (lf 3482023) (lf 8781650087062056714310) (lf 7379454317793767399556)) (node (lf 15503532199) (lf 120958292656136) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 8560136001704948105224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 990900779605344276) (lf 974931) (lf 974931))) (node (node (lf 10182981059645553180693) (lf 1026927928699289640) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3288719401) (lf 1112496870838009888) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 8560009903114404757516) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816731) (lf 1071977667928899610) (lf 17114816731) (lf 17114816731))) (node (node (lf 981871590655615122) (lf 864783497096069160) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 108859637760070) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 8559955861018387841038) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224555201) (lf 11811553316) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191075032088930599054) (lf 8265006128515753967656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 8781280757807751200776) (lf 8523341871) (lf 8523341871)) (node (lf 7047274597) (lf 1044913185855504398) (lf 7047274597) (lf 7047274597)) (node (lf 3506485) (lf 8781650074967428808752) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597603) (lf 3293509) (lf 8781695117560772362300) (lf 1597603)) (node (lf 106113677910169) (lf 1135012667535654956) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241712) (lf 81372987424776) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1049465172316979368) (lf 84672327663636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938927759) (lf 107212853870620) (lf 15973711982) (lf 96217938927759)) (node (lf 128104984289447) (lf 1112470481350590478) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 14765064200) (lf 1794255) (lf 1794255)) (node (lf 8121131093) (lf 8560009910810986151962) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 7986610212) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 8781496932788888633356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 8560081971703559094304) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186389) (lf 1144039659342381156) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 127555362160720) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564941984) (lf 8191075022739054264334) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 122052099571748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3490133) (lf 127556503011396) (lf 4764917767)) (node (lf 8265006124671624773776) (lf 1117019164847833190) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7121298999747529801888) (lf 6493974564656153624584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523735087) (lf 846758097832935444) (lf 8523735087) (lf 8523735087))) (node (node (lf 97317584773257) (lf 139651064135806) (lf 9445804950002544263272) (lf 97317584773257)) (node (lf 33538393350181) (lf 1112519959374577678) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 6493893502061884063756) (lf 5302181903) (lf 5302181903)) (node (lf 991351) (lf 8781442897289941483546) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 1117015865977405536) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098981675319574676) (lf 135801497845808) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 139103053766869) (lf 1071933684510752780) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099734106334) (lf 108862389141536) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615939724) (lf 109961632120860) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 17181892736) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425541) (lf 990888684574605326) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227927) (lf 7305757426680649449520) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92919001325703) (lf 3457381) (lf 1071965570347958342) (lf 92919001325703)) (node (lf 10773132750418941878306) (lf 135798813130760) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178127595151426) (lf 1152996279987765256) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449747505) (lf 103364025614356) (lf 7449747505) (lf 7449747505))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 10335182874) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 8559982881516640485388) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 8191246166121964421146) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50029725442067) (lf 1116978479159509020) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466535) (lf 1044938474622779443) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 9445804899425009385484) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590849) (lf 1044956070567280672) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357582479) (lf 864777994169057310) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 5239505895649074839560) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608643271) (lf 8560172033800502018062) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309861) (lf 999895880608383024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3375481) (lf 9445804931310846591046) (lf 1155085)) (node (lf 15503581351) (lf 1153057303420731400) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 990899679288393736) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 1071938082557263892) (lf 2023669) (lf 2023669))) (node (node (lf 6641530511650192507012) (lf 107214866432044) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362477613) (lf 87968916832288) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364932) (lf 846753699786424332) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 8781695098869074690074) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 126453501706284) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 999907975236206643) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194654) (lf 6493947546356924235790) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1157564759124213952) (lf 882808885621522468) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8191210140077751713934) (lf 1117002670025932840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 6493893499862860808200) (lf 12953575583) (lf 12953575583)) (node (lf 7047274537) (lf 122055320911886) (lf 7047274537) (lf 7047274537)) (node (lf 3473719) (lf 8560172059089269456956) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548883) (lf 3309885) (lf 8560181066288524214332) (lf 548883)) (node (lf 53328528793625) (lf 9372080988917983051816) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 990869992474001416) (lf 12819226783) (lf 12819226783)) (node (lf 8121032745) (lf 1044956069359321102) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095555379332) (lf 3539321) (lf 17180917840) (lf 918820095555379332)) (node (lf 22542605918217) (lf 98415686582284) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 108860778528776) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023651) (lf 130851816718356) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309060) (lf 136352529055788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783057) (lf 1044923081459916832) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 1071933684510392332) (lf 1761367) (lf 1761367)) (node (lf 17249050875) (lf 87966299226144) (lf 17249050875) (lf 17249050875))) (node (node (lf 33537051025429) (lf 1116994971833925690) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 655411) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 84671925010446) (lf 70925010329681) (lf 70925010329681)) (node (lf 3227907) (lf 891820483057057828) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 106113677893785) (lf 1144037459110920236) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 6493947543058389352456) (lf 106115691323553) (lf 106115691323553)) (node (lf 16913301708) (lf 6493974571253223391252) (lf 16913301708) (lf 16913301708))) (node (node (lf 927837191354318991) (lf 107214464483380) (lf 130857453863016) (lf 927837191354318991)) (node (lf 128105521160329) (lf 98415820439566) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758931085) (lf 999920072682881032) (lf 13758931085) (lf 13758931085)) (node (lf 16980582645) (lf 84667764342810) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 116561655914580) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 14765416484) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 8781532961585907662860) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345000124) (lf 990895282852429856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223348365) (lf 8264898033328603856920) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845856923) (lf 140749501890640) (lf 16845856923) (lf 16845856923)) (node (lf 106993846205060452603936802) (lf 882783596853886990) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3326221) (lf 14898937892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 1071977670747471940) (lf 10134610055)) (node (lf 6644080675) (lf 16576307236) (lf 6644080675) (lf 6644080675)) (node (lf 9445602263833815416992) (lf 8191075019440519381000) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203773255855) (lf 1044916484390027284) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 792721505079361672) (lf 954870333587488792) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 135799618797588) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8559928838321111941132) (lf 16040714439) (lf 16040714439)) (node (lf 2089207) (lf 8781496940485470027802) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 1144050657881211000) (lf 101715094446217) (lf 101715094446217)) (node (lf 516135) (lf 1112511165563125808) (lf 516135) (lf 516135)) (node (lf 139103053717661) (lf 130851279847436) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 120957017128992) (lf 2105473) (lf 2105473))) (node (node (lf 18144022421519) (lf 8412526031313100505116) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919687708) (lf 135805659742318) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16443547845) (lf 7305757407988951777294) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 990899681972748336) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3506535) (lf 130855172161606) (lf 110512261177481)) (node (lf 2751782947) (lf 891787497708085256) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172895966150788) (lf 8191147077034557440008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657395038999347280) (lf 882786896194338836) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 29139004497941) (lf 1144021518205829148) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 87964353069088) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 6936696424625011425292) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 1071941381092147226) (lf 8523849851) (lf 8523849851))) (node (node (lf 85232590957989897410068490) (lf 1008893187614048286) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 135802840023108) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 6936642382528994508814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8657838145) (lf 9445732852826087604256) (lf 8657838145) (lf 8657838145))) (node (node (lf 87421577519247) (lf 9371954882630858309662) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671898730652) (lf 6936606350433440595976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 131407143297191) (lf 990900779202691086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 127555160834096) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 122058407919676) (lf 1335429)) (node (lf 10625756967207516225564) (lf 109963242799148) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356260913) (lf 9445372551661757775880) (lf 35738356260913) (lf 35738356260913)) (node (lf 136904835915977) (lf 8781650056275731136526) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3416479) (lf 140752253354064) (lf 1171471)) (node (lf 57727649128485) (lf 135804451127308) (lf 57727649128485) (lf 57727649128485)) (node (lf 647179) (lf 9445624753240890982408) (lf 647179) (lf 647179)) (node (lf 2056403) (lf 1071977667526246420) (lf 2056403) (lf 2056403))) (node (node (lf 2080563219) (lf 878307492533633076) (lf 2080563219) (lf 2080563219)) (node (lf 97318457376912) (lf 96760446189604) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631495) (lf 96766418878476) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598973) (lf 1044923081459793952) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537319477261) (lf 123158725263456) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 14764605491) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 720654008121032718) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3547567) (lf 1153029265336860708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 120959433048132) (lf 1006706695)) (node (lf 106113677861009) (lf 9371810779537410097204) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557105825) (lf 84671522357256) (lf 106115557105825) (lf 106115557105825)) (node (lf 16913301708) (lf 87970862596116) (lf 16913301708) (lf 16913301708))) (node (node (lf 97316511015053) (lf 116561319952468) (lf 1071978771869712478) (lf 97316511015053)) (node (lf 1044936279962468488) (lf 1112492471583473678) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 8560289124092278980616) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 1071941381091786778) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188949) (lf 126457260564582) (lf 31338296188949) (lf 31338296188949)) (node (lf 93091568025198314593337364) (lf 130849266098212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 990900779068473356) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 107762877497376) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506840682637) (lf 6641584557038233780252) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 14898937907) (lf 35738222026797) (lf 35738222026797)) (node (lf 1035953273856082082) (lf 120955808808974) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260687) (lf 122060555403300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13356032135) (lf 3342687) (lf 8781695121958818873412) (lf 13356032135)) (node (lf 29139809902627) (lf 16577691699) (lf 29139809902627) (lf 29139809902627)) (node (lf 1614019) (lf 792708304429416456) (lf 1614019) (lf 1614019)) (node (lf 139654017433774) (lf 7305703368091958116372) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 5570256915) (lf 107212853051420) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 720660606197432346) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 81373255860236) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259515496) (lf 990899680496353306) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 828750302635278484) (lf 711654512695427100) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 891816085010481203) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 1071977666989375500) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658083961) (lf 1153009474127659040) (lf 8658083961) (lf 8658083961))) (node (node (lf 52228882915343) (lf 9371810766343270563868) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 1153057309192093790) (lf 106115557187765) (lf 106115557187765)) (node (lf 61029808365639) (lf 8560136005003482988558) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178785) (lf 891809488611885104) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 1071977670881689670) (lf 7379454313395251101828)) (node (lf 11342766243) (lf 9127780360) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 103363220307976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958547) (lf 9445615752638705991700) (lf 958547) (lf 958547))) (node (node (lf 10182836931263069331474) (lf 1008913529518686238) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 26941189365801) (lf 846764694902824992) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 87970325725196) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114833147) (lf 127553684439066) (lf 17114833147) (lf 17114833147))) (node (node (lf 102815008776339) (lf 92368640770088) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 1071964475467087940) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 81373390077966) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358772929) (lf 882802288551657508) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 122606218043535) (lf 900815594260381736) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 76974940848136) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266164902) (lf 9530114062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309873) (lf 1044956071641022512) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 999920076172542012) (lf 1597575)) (node (lf 88521357631633) (lf 864793387331960876) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567473) (lf 6493920521460625080328) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108474212521) (lf 9445804900524521013262) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 1153052355081388112) (lf 9961593105864873598986)) (node (lf 89464347826477860678582308) (lf 1153057303689166860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679555) (lf 1044909887320621064) (lf 1679555) (lf 1679555)) (node (lf 9224480056518695862450) (lf 8781695095570539806740) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 109964250529850) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 135802302988324) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 103363488743436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719037) (lf 792721500716531744) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638235) (lf 1035951069262037088) (lf 103914654638235) (lf 103914654638235)) (node (lf 67624059232283) (lf 122052099571763) (lf 67624059232283) (lf 67624059232283)) (node (lf 141302345474209) (lf 720654011073822734) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 1153030364848504868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1153029265336959044) (lf 1543626759)) (node (lf 7084274890716363292816) (lf 9371954898024021098554) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197695665) (lf 8781343808202534502408) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960495) (lf 8781370836397368541204) (lf 7449960495) (lf 7449960495))) (node (node (lf 88520417976457) (lf 126456924602470) (lf 8781695136252470034526) (lf 88520417976457)) (node (lf 1523886) (lf 120958292705294) (lf 1523886) (lf 1523886)) (node (lf 5436465167) (lf 9445804897225986129928) (lf 5436465167) (lf 5436465167)) (node (lf 16443547829) (lf 96767358402586) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428900450345598996) (lf 1008922877850550356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675520925874) (lf 891809487940640816) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846119067) (lf 120955674951692) (lf 16846119067) (lf 16846119067)) (node (lf 141304358887615) (lf 8781532972581023940640) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121508719730837) (lf 9150341751067296202780) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 15972810803) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328208785445) (lf 7305703364793423233038) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195157) (lf 1153043558988234788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 145138219294726) (lf 3342691) (lf 120959567265862) (lf 145138219294726)) (node (lf 55528357437477) (lf 1112477078017802248) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 9127100424) (lf 1613893) (lf 1613893)) (node (lf 7449944113) (lf 8191147083631627206676) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 14161191059) (lf 14161191059)) (node (lf 97318524477583) (lf 1112492472388780058) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 693631310845132812) (lf 5704933395) (lf 5704933395)) (node (lf 13872528070710259417144) (lf 891797393983979546) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 864776900026302492) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 16577429564) (lf 1515671) (lf 1515671)) (node (lf 53332690034775) (lf 9445732841830971326476) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658083905) (lf 130852622024736) (lf 8658083905) (lf 8658083905))) (node (node (lf 88521357615247) (lf 9150620974244193681436) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 1153049056546455603) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118569510) (lf 107761669537806) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178789) (lf 8560181059691454447664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106507) (lf 3391859) (lf 9445732873716808532038) (lf 106507)) (node (lf 11745419427) (lf 135804451094536) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 8781496930589865377800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007667) (lf 9445624759837960749076) (lf 1007667) (lf 1007667))) (node (node (lf 99516071190675) (lf 1035935127954047016) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 1112497970349654048) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 8781370831999322030092) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816699) (lf 1153042461221715994) (lf 17114816699) (lf 17114816699))) (node (node (lf 981886983952629915) (lf 109962438246440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 16577511494) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 8781316789903305113614) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956119745) (lf 120958090608676) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843104918) (lf 9150449844055423057960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9445363544462503018504) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 1071934784022380558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359031) (lf 7305793462074738245692) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 873787397950718084) (lf 3342661) (lf 891820483728162884) (lf 873787397950718084)) (node (lf 123705863954585) (lf 1144019866924613676) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228420168508112928) (lf 990873291008933896) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1117020816129196200) (lf 990876590349172756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113810124972175) (lf 107212988088350) (lf 17181671552) (lf 113810124972175)) (node (lf 128104447402121) (lf 693632411363393550) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794243) (lf 122054918258696) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 8781370839695903424538) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 16576544804) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 882782498147827724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549853) (lf 8781442900588476366880) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506572230805) (lf 1144050654458658936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107355) (lf 135805256138832) (lf 12685107355) (lf 12685107355)) (node (lf 140752589668512) (lf 8560009904213916385294) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195149) (lf 127550328799268) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 130855037943876) (lf 9597689991)) (node (lf 8265006124671624741008) (lf 9371981940512506298464) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545776) (lf 6936696422425988169736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076833839) (lf 882786895388770324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 720655664502898824) (lf 878287699444989976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26941055082509) (lf 1153019920428040206) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7231763265011608305676) (lf 7449862223) (lf 7449862223)) (node (lf 1040503) (lf 7231970438291049119770) (lf 1040503) (lf 1040503))) (node (node (lf 84122774184073) (lf 1144037463741677664) (lf 84122774184073) (lf 84122774184073)) (node (lf 466995) (lf 11811577904) (lf 466995) (lf 466995)) (node (lf 139103053766813) (lf 1152998479011381260) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099734106302) (lf 990900780410650656) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8117414157133615890572) (lf 1008892084880769052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221912093) (lf 127558113624115) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789637) (lf 8191147080333092323342) (lf 15369789637) (lf 15369789637)) (node (lf 3375385) (lf 103365904662576) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 1153030364848586822) (lf 92919001325701)) (node (lf 10773348923201055662114) (lf 1112485874110955528) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 125908377215173) (lf 7231916385199915925512) (lf 125908377215173) (lf 125908377215173)) (node (lf 8657903697) (lf 990895282047123476) (lf 8657903697) (lf 8657903697))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 131403519221903) (lf 120956614238234) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 8781343810401557757964) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 10335420442) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 1134992877669023772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 1044938475629772860) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 5682263785514463297550) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658067521) (lf 1071977668331552800) (lf 8658067521) (lf 8658067521))) (node (node (lf 122606352326807) (lf 963857187447603230) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 5460866824533992112136) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777095) (lf 8781532962685419290638) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375401) (lf 1044931877553176624) (lf 3375401) (lf 3375401)))) (node (node (node (lf 147336437276682) (lf 3408249) (lf 1802320) (lf 147336437276682)) (node (lf 15503515783) (lf 1112467182681440268) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8560172030501967134728) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056437) (lf 1153002877057892372) (lf 2056437) (lf 2056437))) (node (node (lf 7822122132367603810436) (lf 107215269134380) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477609) (lf 135800424103968) (lf 4362477609) (lf 4362477609)) (node (lf 990909030104334484) (lf 882782497342259212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025499227619388) (lf 9445777885523826507802) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143888236565) (lf 139647641436204) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 1044943972181000243) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 6936669404126758780942) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1157564758855778496) (lf 891816085010481188) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1318945) (lf 9150593959243499175976) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 6936615357632695353352) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 127552879132686) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 8781532987974186729532) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a903c0b7240d483e021836ca413482407f520d817646de25591b68fbf015c02a837b0fbd449e25180bb224d1fae1a787fb11061fac166520b8996149c2c9857aa413004c0355207895606bc902c021010d1e6e404879aa40706648994075854a01ce039800b00e9480616a82b490ef0d3c33d88770ff10b9e02482e7014947fe0f3836ca3fb14a434b505da0ba12e425d9092a3f706f44a951f9854e0db23e5c88b0f9547de310861f0b5217c236cc6d90f0147d62d885cb090a18728f9cd191e4e060476151f18f2a1e7e445879ea3df114c25051ed8836405286bc32321ad352e6a581891de5281e37a8740940b28145008751140d47ae01f91e9804601aa8f3c73705d2193a1d4c32308060ea28f1d1e3031e060c66d51e585ca43528f1ccf103123a6a8f0c3230751146e365851a90c7220c43151df89b61a5a8eec29521f5386e0c1818d1c35462608b9188a3b706ec04351bb83d646ea8ecc4e70aa1475e3ca87b791161eda8eac0f30f7321ec3dc4851910221423e4c7c911121f3a8e9c03f015602928e8c2e50c9d45f6293917c8fab084c41a88090fa944ee20a820ea0bb41d482e84bf20b141d625a84b320e920de89d8836a39f033407751cd8a6212828e5c12701fd47262998176a38f1cd4327512d894644b28e2c4550d2d123e0ca848f010d200e4458802a2d30e2c21e448f893205d2246c48f091a45a28e1c14300d921be0068178900b21bc40247a790121e9a3e9c86f0fa5470601f80ab014546fe06a9132a37b00fc05880a2a37703548dcc53302e946de0d78086a36b1b2c36385828d2b1b2c363857886bb0d7434a85eaa367177c32651b18b1a427a8d7c0b5235b0b7c052519f83c6467a8d5c39f02ed1f3643787cca353009403847178e161c5c34b442b885610e41b651a7892e46961938325003d468e146825ca343177c23d8474a33f0b94054519d85ca02923f7c84d0fdd466e0f1857aa33300348cbc4ad0119465622890d906da11d423b826f098a007c2718518a327464414f836ca3230a9c0a38070a31f00ac25184f708c5463625484a0a31701dc0c5807ea31301bc036838f029d461e0ee81e106d9461613590be8b03129c046457d8b0212742be5183823e14623fbc6c7080a1fda3a0c6c70e811d2e37386bf0e9618f4396518180aa1ea63d488890f2545fe1ab835303f945f62c9854ea2f7205c4185179810245de26991758f4e202441a514581021e8402b879790f61e5a449d145112543e636290f8a2e70e4c87c517186ae0d4c0f9516f912a224a8b6c525039e05828b5c229088545a60668160a2cf457404051658f56205e4458816a2c705848b0d0e10f39457e03f845b22bb1e9c404881ea2b70d9c0f95159904a21ec3d6515790922224417515581d60cba8a9c2750bd9052e1b1814aa2a316ec34b46df8d8a0e4436f440988121932875c6bd0d3a436c36a8841a28a21023efc297069e43ac3ef514f8d660cea197c319065d453636386ef0e79452e4478836a293221409c514786420f741c086b30671451644a887ca287203c440c883110145063578726a27f04ec442c78d11090cf6190833c83f31fc443f41f583ea0d8c0fc48118f3e222c3e8478f8f1e204289ec3ff08892116422886590ea219289dc88f0f8121ce2d485ec8fe3223c3f847f78dee1d023c8c7910fee0d3a42fc89510bd1f8e09b834f21d61efa36fc6a70dbd1f0e43a887285330dec14c813b0fc621d43e151398d6e0cea3e2c1811c611e363c687c48dd30c8c36386f70d2d0cde190833686770c8419d43998dd20c6c1cc5137912a210289ac6ef0e7d1eee43787baa26714b40ba433586420cd2897c6cb0236136c28c51198d8a1aa488e49f98d8a44ba4fbc6c52231111e36482790b5a17aa0aac67f0d1e14020a6c15506ae0532221c44706a6110a4fac9f913ea1d444fb51318e321e042a4912f87221aac371512d835613dc2a5512b83b644a606a8174a24f06bc0148086a24b1dbc1ff874090d7069c0138086886f10dc214836c8f131e24435481990f62062891c4ab004e06d404350d38052434a890c34f0fd6220c3fd447588a211d2282c029094e022227fc4ff0d06141288fc67f0d1e13f23f6c8750fd90ac613a85ee855b0ab41aa82b0a23b0e44371511b81f6140a88cc3930dc51b7635486dca22f048c2bb840b0a321a3c3a0511581460294037806d0246101c1c790d8a2270b54326511187021102887c29300ad44361258696a217050c07e5109903a1f7642687dca20f14bc34b5105873a07640b95103807644061648094a1ff14cc25050dda1ba020603b8080a1fb0a3487dc03500ad43e635386e0812b01e404a50f7851e16d412f50f585a60292879c2a500dd43c6037806d21df0e3c1554877911e21da410c889104143b63ec888b0f2943ae44a87f6a1d300ec04a456f88161bbc2b750e78f3a439644487a8a1c705041b650e191121f2286fc7cb11161eaa86ec25f0fb71e8443d87daa1b71354285456f8d8e15bc3b58740a1b31b2413a836ca1af101437b83a8a18f1a8486350d5899e02a2869c4a708c943461c7811b0a3643140a884c5008a01a423a50cf871608bc0a950cd84fa17c2865c63b04da0b32864c2750bd5431e2fa85a30b71431608d8518a1870a8c14e836ca183013423c50bf8b461752367c6bd0d9d) (ReplayFast.packedGroup 6 0x20496fd15d08b94b763d592db8f3e020296cc4a90c554b5e07e80ff0d720cda96ac6b706794b4e066818510a94b4612585c8a59f1c6431652cd88da0b1c965c5cb0c994b262d8845ca58f113c25284a0a4db12ec93652c590e61932961c537074e05e2960c4c121b54afe1418056a57b0a0c87d529989824a6295dc3870dc14ae606b84e4a56f4a6c87d410788da45648744101820e003408052b5857e0a348a252b3858e0ad2958c00321b948b61499273245a015a957c4a50b7e171c956d1fd09414aae29a869690c3218441285b8a55312a431392a78e3e47be38691fd23de1a5a952c1d7246d4a8e128845ca5430614926529fa3e201fa94ec2bf21fa4a6e8f88080a4e349c40405299839e024a94bc4ad004202dc0445295899e4702949c2a5061d253622d894d01d6260a948c79f0105495e0129256842b02c401f821503c20774947c88b00d54a363898696a51712a48cac7190c4d1cee26380bd008a1294012847d24ae118c03784730292050489791950e760b74327485b817a011422884a5004a11f492b918308c601bc0a185bf0b860a6c2f5885aa5131bf431352878f021dfc3778744a50b029410b80a8a507101437b8744a2a317048a85281a4f2117293fc5a90bd5219624a862a869f21941a7527d8146011c1b6527b8de618b291fc4c3247d124e3e68492a4f316c43155277a45a116a871c14921c549d628a8124a4db16d493652738b6a1172938d0fb24df095c22e526d88ba173440a882108d9216e42d8476a4d710048f0526982da14d429b910d0571499e25285c70c5e1ac4233526588761654188831505a2222c0a081df2479498e411879f00fd49863588726a4bf149c262918ca4bb20843c9525b894a170c31552598c5e151c233525788fa011403652558e6a1922929c6f90751494608e8121003d493e8728092a49b03340b050ff899643fa04cd0df0131492e13280f30b62139c2335249808a007a923c5b104bd4916916845ca4870e1419b52418176141291fc02f220148f621d923b817a08fa91cc60300ad48de0c99128a46b0b441b65219817a0a94189446f8b96141c23751e98056119a8f3c193217d474600782b4a367050444551a18b9a11b28c9c427243146460a191e8a30b128c01584f708cd45b626391b2a2bf14948b15131859e0db20a2c02f012504f609e814506d9446e2638472a22b02d416f84cf014d436e0178094a1a3132402580a8a17f035407f50758bc20a0282ec2c921d122560e78855111f0004049488d8bbe11d2445c29b05420db2444c4c90096028a441c02f0f3a439404a487b895244c243cc023232521d601f911490bb01dc8af485b89b6434242cc4cf23cd215e011919090ab01ec8b6484d8d8246123e2c1850f891cbe35c911a8d871b0485f45d78d82175a2e9c6c10ba5176636085d88bab1b042ea445b8892116a22cc44908b11176224845c8a171b0c28546d38d86436a35ec6bd0da51b5e35e86d68da31af436846d58d7a1b52286c6c30a191afe35f872e8e631afc398472d8d7e1cb2237c44b08dd059e03d816682bf01ec0af416580f605920b1c07b02c511b6225846c82c301ec0b0409780f2025a196c3190659024603c8090813301e404c409380f2024a235c44b08d501fe03b807e810701dc0414847908e4172424c4cf23a1211e25890749027131c8d0478590261e123ffc8130ffd1f1e40987c68f6b220c3da40d19106034241cc88310b5202644188388f1720243c547b190121ec23fcc88b0ff1002644580088fb3222c3ec483d90aa211a416c855107920ae43a885c9053223c4464825911e21623f2c88f0fc91fa644a87e8900f2134403411590f604523c3c87b0f0d1ff643d88248f7b22243de478391121e0a3fdc889109119ee43c867a8b4f215c2d34493905a124a3fcc82b09251ef64148492869f1ff41a747b58ff60d3a3d9c7f9069d04563de811481a31ecc06847858f6a0342004c78500111e2e3c580088f0f1e1c00447838f060022874c4bd00f243a28c1c02508c945ce36291728e970fd43a551538d92454a89ac4e323054496363913490e71b24439511d8d8e449288bc6c7222d1b7636286dca19b1b1488e42b18d920ac223cc45108f111c62288470a1831144860473d8d8e1cf23a2c6c70e891cfe363873e89cb114c27246e38d8a1b8a231c44f08c51d0e363874281bb0c9c06e46e18d8a1b8219cc321067117b636485eca1931b2486645f18d9217c22f4c6c90bd1431636490c88bd71b242f545ef8d9217ba23bc45108ed11ce22884728b5f11542d74461889e1182233c44f08cd119622784648d171b2c86245178d96145a28fc6cb0a3d146636585188a3b1b2c28e42e7899e0b9a1aec68b06b9463e227918ea233185488c50d3889e434a919c4e70a9548c605a922f8096132487a516380ee06140669163010548b640b8794a457131c25051fd8a5647f2914c2a1053607640ea836ca43b02d40a191eb05420a6c8c3921d046d489e24a849d0a95489605a81d7226608f400980d9084e10d4050922385ae0db22e2c5bd0b8a1a5a910c44f091211928cdc4cd0a4e164c8cd521f85be19328d6c4cf235948768c380b5084e0c0c1b680470141486e05d84ab011548260a19208a43310d490752178de60ae2907c041241d48562e5861ca42702ec908c4ab035e)) (q (ReplayFast.packedGroup 6 0x1d0a50cc4ab037202324fec51b271e14624fdca3d13fa17ec4fd4a17805e4eb402b46d98e2a1b62509c1b107cd282e5058a1d14260eb450c4a0b9416285c1da8a0c94170ec41de8a0aa84715744215421a48a0152a03c0fb280d507e19283230571507625b8094a83712dca0cc02f23020252a0bc1b10e3a1532a09c5bd2825505686b82b8a827176c97e4895a1c243942608894a21311748848264a82316c4985540f8b7647f2948d2f125221eaaa06c81908b9502e192824b23f9502608e801ea80f1ae419d4091805e0242a02c40708060aeaa01c4b7012d500624c8626a7ff1c649fec4990c594d9e34f9366947b181c2fe8a3ca7f7459c22d53f9893a4fde36486c70c914fd60178056a7e71264046800f057145968b290e8a7e3439487450dfa5e2215686f8854a49f00bc927879ca7df07042bd488f911e05829f6c7a10f3e2064418845b09a6139c2c2854c8aa700ec236454d8a9a12642a9448d82fe1232877c06d00de09c4877535380424d4a9f5c72b0acd4fa61c782aea7cf00ec23553e5804a11f443a53e3a1c64a3a8dec4cf23791f7e0a18023084e10bc21a92d7241e034c94742ef805e436c049805700aa0fcc08582ef04d21f7a9f0c147066203f2947c0bd251d4f7e24c93dd873e05e49edc01905714f6601a846aa7af01b4037811711154f5606a839f02f14d4e2569352a3a7133c8e9511d8dde15ac88e53d3803e469413b836c8de31bc425053d187ea1cb29e7c5f70d850ba617481e1014d223623f804511194f3622784a309414f2e3bf877d0d4e43329e4c3f923c108b611683db08814f1e02584c901494f1634e8137110a1af29dac6b30de647841a983368ea71a743a993b50d794f0e07581368fcb05a41d447e18dde1d0214bc297058a1f943f053c18a4e132c25053bf8076024a9b0d3612251209614b88250b714ef601a932b08921e54411883100aa11ac269812b0b12082403f885d0f42210c40c86a108b908fe05a81e3047d48960cc9224a77706649dcc52d0a95209641287e0a76f1b449dad14308394ece01393b1836a02329d7c0290b864eba9cfd39f09a54ebe92c808ca75b493c3c9512b832644aa9d5c6c50c354ea62e19184a74f20c426953a588760c529d1c1c3274312dc9d084d2906b1ec441a486b817621aa9d0c82f21ca05129cfc79b10694e769ce846c9f7b12c47de52db806a4caa962c7190a91371e25b8dc684bf1e943ce87dd104211b42fe85f504bd3c8e25892db1e4545d63fe8832a22b0b7c26782e7258a18aa802d17500fd3c8e01a879510463c8a7dec03500fe1e743d088210f2e3c8e23685fd21f5371e25884b3096a3c8c8048fbd1b8e40140f19114a73b17e487d539ba5de1a5a9ccc4510b5616a400f847708ea131489a53978b22153a9cac4c10396025a9c9c5e306d94e46884845ca71f131423a538da1ca4dba9c5c53303f54e2625e814522ca11729c3c49d013e44a29c2c6b7066d4e0e22e881d103e1f743cd825f0006015a869c48921a54e062d89288a6ff1bcc8f050eda1da097a9bec4ad01114dee884825ea6eb02bc9ba537985060c3a911d22326ef07bc051537585a6029400a82b4a6e716a434b53718a6214bc9ae536f807612f404951cb88b6015427391caa5f3120497c536d8912463a8e0d1c1080e474a9b5c2c9012d21d6264804508ea21d4239536980424d4a880c4c322014d9e1b986d081e303c40008054a6cb033499853638dee101439f5361880605e29afc5370a6a4d762df85c70d2d4d6e01a91a124ba4c22246c02f26121e543c987cb21ca12328c4d18900d94d660e18144a6af068c04653558052129c9a9c0b901114d460a380fea69f11f48c75337807e02cc911888b266d4d3601184f7230a03fc08286b7028e0cda9a5c5db25514d262d890dca68f02849a2c1e703d2222c9a1c36d266f051c8f5451d824614728fcc03f266d0a7e14f91f8a67f02cc99f53418f3e462a99fc2d325254cf6293918ca447028c91180a4a6770e1419c52dfa5be020a99cc1ef03e20db2911c40724454cde05990f4a66b067c06a8178a6671e8403f5331838a4cbe2928160a65b1034186532b83164a7c9845329808e01241b651a1897646828ffc1e923fd452e264883b88a2463233dc4ed105a19ea415c4d50b4613b42dc882b1075210e26a850b09da452c42153278f920832992c01f0a2714b406a81792266100c27c8451231a4b0c12584c50d2e07ec278851309c948ae228922aa6474c6c10693218fa61eba85fc19f217d4c7e027836ca637130498d448d83861234049531d819a03c298dc1cb01254c6625484cb21fe11549545317807612f498ac1c303024c4e04990e700fd13e6254871f09f2154295cd2b90d2d4c4600c82b4a61f0a4c87d530d805e0152985d2df00fd4c26096805488030ad415c827108020baa446c4c7111916060148580a60f0ad4007808ca60b008405b8086a60712b405d808aa60301fc3dd87a2a5ff0afc04052fd849616ba97dc6ad2575458e0e79162a5f312942e19182a5ef4b748744075817a01d297ac2cf05694bce040898304aa25da978c4c1039e025a977c0fd0d7203fa42dc6f307511cee39d885aa5db078c26691bca5d702c426782e7230e46f2974c0b1007e4676267919ca5cf165c2a752e58492007a8d7c4cf235d4b8e15f85b525c3) (ReplayFast.packedGroup 6 0x1c948d582230a9d0cfe0ff8045159204ec0be8191067e01bc039800d17562b745a884a9226614b4392821f0a9d0cfe19f8383066a0cec8a786b907ab2eac56e84a923650cfe18c8982827701441a2833f063e0c6403f87a10f7220640778127027601cc3e08829129a19dc338831b07060cd48a783ab0e06257c1ea8988873b02f422b8bab15ba06641ce819112b10e7629680d9095202f418b8a4d16a21c94217854f0aa2284c1f586b9073a140c44584df00e6087c901404380862b22525c31f0632475403f4043a3b22cec5c784510086497c5cb404380862b649698955830a4582021cb8f0952292c18b852d12aa0b1c16782d100861eac3cf807f231605f457c80d9017a53624aac31d063251bc8058b1b284a0b0c3d287dd24f2098a021c4c114960c5c04b81c1039646ac57c900b017a0664901819112aa00341688042a3b32e3c2548451063e0c6c18c9507095e127426284c7172e2edca8482c90f56025c97881c103962b6457c81992356402ca12819105821e943d088070f720f2c8ec80f2aa0f2e3c99e9507172d54263cf92ff1635541e8c685210a5a2c6c56c82bf22c554161fd82eaaa071c948d954238e4a18ba9dfc31d00f2112418f803b0012208c3c387ad0f0620bc40a84bd068a19c49df845b2852508c23554f9a5fe0afca4cc7a50fba53aa9edc4a92931455e1cf93db02e521e68ab856683ab008c89581930286522c03881d903aa008c06a801f04de21e4a7c81faa20b0354882842f03260e7ca5b82b907c60adc0ea8015001e0cc49e954df8582537aa80c31d063216d4a7fc2c304c553f616a8310a9f704f407e54f9804603548ac8143032602f403880fd07060aaaa7bc2d528dd53d6011814323cd53ce18f831d0d5910262048648a9e316a430690c4a9df164c2a554ed81aa05e489484030046050c06c928ea9d70c7418c8262a3ab47543d0523388b648cc03f54e988922172a73c12d01dd53960cf91bea9c711f48c151a3863a0c648d154df86360c640c794dea9c314ac9ae54df882a0f12980c31f06324c02a6ec03500a9536e2589464a36714b40d28550a20b065c8824043808601b48d9806e8087010c02094d9a1c6222c03951c387360ada8acc0232385440e01d84bd22b2440aa6bc1e1053d5356012848121e5534e26284a0a9a305d424e80a2a99f02b490854cd858e436aa65d1f100b5532607b801ea97712cca5d54c7805e4c6aa62c4a1238b114c8e2536582fe4d9298ec17f2639530e9668792a6f30b1c9bc522180564882895c53322555306012847d08c552fe40a881f21ca1e6c04a82f500ad4ee625593b8a97b0adc054925382e2494a9bdd37b08b952ee2c484d2a97313040495323807e02cc8d6432d83964c8a0fcc32d03f24d9aa5bc0d502e552d625285c8a9671d0c3fb83ff07cd47ce32384a08d471a8c19751e3a3c647ca99dc55d28b503ee35c80fb267552c634d860506fa1b4251ec37f14794ede08681368d3f0dd4303869f0eca4edaa57c6990c0e1b42196c69f065952b61c094ab8d660cdaa54c773071a43e2a53c5450b41516634f94588d7f1b9c35f54a583be0794947524f896e493c03f54a18fb6098a9a0c71d0a9d4cce9a088308ddb1bb435f4eed83963bb294fc02f253e015a3dac38322711ab63c3933280731ab4a504037806e00e43da54a387fa1102a50c3870dc54b3625e92cc900b20143d1549f9ea20604775549d8e3618b2a4dd49b1b3207146fe549b839e070c7a954998e4a18b2980d30101dd525e459801ea92b1da487c448f83ae06542478087002612540515493807645668ac91a0909f1ec442751d385ca474a391c7230d2d46ae29681a523554f560ce93d48f2300c43c854918a9e152c25087230e2213c48e254278982509aa47c04500dd523601d91a0a917035491b853522664bbe97784fd01fd522600a844708e9521e0228474a90b16a42f4405980b2475c0775483824e016aa40c17b05670064159547f806a43ec92e91a0a8fb00fc150829b230e0282a3dc4ab0346481206cc0d903aa05d2a3cc0d3027e040a9dec4b1277951de24c862aa8eb0fdc39854738396285a90fc4cf243d51c6267804b0bca11d29cec831105e20cc40b88210f2e4e7422e546f873e0ada9f3c4bd27cd51b625493c128d7281c25052cd8076439441092cd01294dd605782d326ea47440445375892a4dd29f7c4ad01154f9e41090e500764f9c049850727dd51a601782ef04ae015aa33c02f2459519601a846ca8c716fc2e391fd0a9148ce0be9232a3b31bf48ec5161a2c201faa30d0c306da517e216830ca8bb1c6c31452c58a4e164496253c386e24f0aa2dc1130da551661b986bca63f013498f5457820251563568387066d514e2538462a773068c9dc5451912a1e72a27c02f096e1e743d090e50f2e513604a809300ae015408583f304d20dec3f1544b83122252a24c02908cd511e01784b7288b4e7c02a479180661e42a21c4b127b1510600c800f020550fe26a84eca87b0ff40fb8357088145de8bb807e93470cac4d1543b805e12dc8c0d181028950e60c0807ea86f012c2648472a86b0e2c22054338236146aa18c5df0c35052e1c5814b088150be251942d804a119aa15c4bd27cd50a625b84d2a84f073c0a25425832201fa9d6c2c301054e3e2518460947b1a7435e4a1d8816))) (q (q (ReplayFast.packedGroup 6 0xb4ca3781ef056a092415b833f061a0f4c314862d0b6212a4555930a867f290c1418309055e0e0c1c8833f0b622b4219fc3190c5618a4254871b07b22aac4e389c9138a18043b28bd683df0b4c15a8015056e0c5c18c81ef0c620cfc05080a5061e0c441fe8495099a0a8c580862d25061bcc38193c90fca075c0f38b1b0882430c38c8b2f14890cfe0f782d3016a1cfc19f8ae71622063c9858b25068716c496c433f85a60ad400a81ef016a1cfc572801d056e293c1868b310b620d0c577930b16b205f419f818b231a2b4c9c38ac4966318c418c862b0c52125425486f30e0602a49e487e503d64a0c58d8b03165f063c5ac4a4f8506293c2d88a78949f07bc16980b50e7e0ad400a82b7062e18ac314849509521bcc05484030752079c52790c28e7f0adca3791c307422cc42d8873f061a0a0c568ca7915a11cfe318831908620f4c1e883cf0e7e18b458d84a9165d2b465738ad103024c2a598c6310c522cc438d912496630c64315862909520f5c1ec8b1b165f2aac5814b1b939a18f44e14aab83022b7a53cc31d06322aaa0f7c2d3056a0054521831f063a112403b81ef235a48bc1878a7917060a0c585c03521f62be63c1879283df0c5c05a81ef16362cbc5858b63031e2be258dc2d3056a092400a82b7099e4fdc42490d521ae102c0f581e70fee430c21b830c83df0c5c0f793db178907be16991c3056a092400a82b7099e487c9fb884921aa51840f787f70e3610c4314860d06192c6696882b8956b12a439281b122f92aae9c8826082bf06140af4aa5807e222c030940895431abc2e44a9f892a2c0254cc13f23d5290e0218ab5154a010c55a8a4316322aac18f8317063a112403b82c306862be404085b102fa06240c8818f0f3a51dc54f8a9915421e0c01694ec956b4c8c55a84a9267e18b438c8b3116362e943298b9a96632e845e8865f17b12c6e32a865917ad2c669ed8ab596322ad45ac862b0b620d0c5924b19956a2c640218ab0963302cc5804b0f822e053a580c2d30c5a0adc1e9831095f301fc3d2880706360c641618343079616c437e8628956b010c24a91f915692b9624e94bc95bb064ca454ad9816251f2567c68727311d4e1bc875295934534a59469f85fe1a7a539c4c128e5299e292916294b30dfc9e241f986e607e2526c759295d292e01193e08b4f12b49d7422d870208b2026c04d24e9034618f80d0889b11342d34785863e1e12523c02328f1123e056848e8aa712f42a946ed87e21bb24a6c597282d21361eb93b485d3133c17447d78bf221323c3c4ab27651c0e1ee94ac8a2700a4a294345894e51220eac385280d059636591348087010c9ed8baa827702f421783148087010c0b281d5068a2d4409d87d701021e943ee8513176e1e1c1ce87028f0f0d145a4865d1735010e02181d509520d145a8844900f20c7c18e87d701021e943ce87dd0f0600bc4a68a58808705940ea84a9068a2d4409d844900f2023c18f831d06321e1c3eb80810f4a1e743ee8783005a291c23f80430046215c52581ab028601c496b828301aa09745684a4b88a20c5c5228acf033e03549924a478fae2c644a6d27929d51f5e16082c3161d1e1e18d8319031e01fc3d287dd100e537c58782c329d64e041e541d5868a2d4409d844900f20c7c18e8a4f15be2d0c16080810f4a1e74403878329be00b401d802f16062de453981d508fe2efc3318b8e83ab114422b808f062e075402147038caa2c6a338c4c321b5144e25486712a022b442898b188ce32b945bf85138a5a48aa1ead17b08b90d161ea851309520d1409d867116362c645688b2d0a5a48ac32a8bb68ce312a45a892790685144e5a8813b089201e418f831d007612f43c1878729e61e743d6817d032202040498ac9058607048df8ad087ab0d145a88bbf164a0e762da8342868b2d441a283d509520594316862b0e3216c41ce834316350e762548b5102760d0c5688b19166214b4915839c87ab112403c831f063a29cc01787830f3a02041618b24868b05945d584a916a204ec04783170c5618b42d885bb0b821c341a18ad11632291c23f86970086036c0228023033e1144296801f29da144a1a1c2c3293202020b2cb5102ca112403c831f063a00ec3c187d7068612a418e83190c5616c4a7f8b1a86872d445c78165889201e418f831d00761e0c3ce9425277d04ee09d818916a104ee03f879d112a04ec5d78299175504ee18f831b00fe1e7487081650a42057c0e088950f4a201c03c844929e600bc01d813b06322d3c5bc8a6716fa12a42c983431592050c0d5823b0a9e103437e83c686870c7c18d807f0f3a43840b2852102be07043d288070632292c98084e7024e152437e83cb078e0b04206923b166d04ee18f831b02760cfe0c0818915dd0a662628451267904ee03f879d21c2057c0e18b0080872b2419f83d50086062c0c88aee8087023c5648043067e0f54028807d068a0c7c1a1831d063201fc3d287a10fba1ee4077867102762bbc57380c305865404176829904b919c603f879f10621e9440384b706360c645a88b2105860f1410584d287ab2eac3928b010316292c27383d4873b19645db433f95920e74338833e8cef14b40cc854e8ce30c6c18c8bab167e2b74254852d033219c45a8942503220b043d28a4b100e139c1e586fd0aa119c60cc852d0952) (ReplayFast.packedGroup 6 0x62c61a8a55184152be861830ea95b043442151cf8642473aa4cc2d50575523e6e78d8b1c0e29546ba4ea994aa3aa2a45c73528f151f6040879f10621e7487284b723e205141039428a8f30b543275473a59220c2a30d2ab1e99514e16990d0a8931dc497d542388620c32a0bc38d08814b2640b92c8840312dc418882f10661e7c872879700fe0514100930ca81310c41885407a1e63d12a02c21d24314fce41093d8a7c3062477050cda50e4f2c866867f0e894f168548ca5111a41a297ec5e525f94efe16a830ca76b011423b531f8bba4bf2965d31f0a2a11e2185c02f261a015c0938283046e4b2c1855181805e46029d7c6c70c9544169ea849f22094eae40b882f10661174872879728d14e76007810485df1e543d582eea733154c82a53978b0a50a29c9c32106460f8a9c8c7a921b54e060a18074a3e302048f8930ca6ef16c497053358d8a1b1c3bf5325808a120a8e4c1db032e0e7c8e453078c3a4c062e58552a5a311fca4752cb83820b1c04852ad838208ea955c4c70bbe444a952d1870efd48ce3cf8817246544c655b8ab9226149f60c081c5174149d6a32926b85ca4b2a597c5490a9e139c0be8b2e972f067c5cb4b7b96762dea523c18500fd0cde09285170d06136c0948a4703520cda92fc28d29964bfa926d08b14aa3b92913c495093a133491385510e3a167a0bbc19902ed48ee0d5854c905b20b402a5223852a51fa8b0c18122c24762312c3210205148e31285230f7947660c09330a3ab2084a6d51cf87020db28dfc323064a0aea8bdc3310201123e8bd848ea357035c27e519f899a078c05451878c8a186a8bdc00b001a02b40eb819529a1160e28d85828afb1b2c363857ca2c7132423a88890bc607840ee829f21c601ca8acc2e50c991046a1f84110fad453e266919ea24b1db48924f4f87f610fa5ebd4ab02011f260c1812d0656473a33dc4171e9d0e5e3e48bd6819f060c9988163072e033c33d5135824e0402879c12d1cf143661ff8742a1ab52ec7f65075858e192a626c035182304b4a104867891611d2430c527272d20b607187828a13168c43085d4882320b44334211899e1b1c36482e50ca104a6011813f01a603fa08ac03f23c9032e20881cd041e03a4108403d819600f4094850902292f660ce817882df045c1b64125827e034c092411d814a126c266801f0576028408e816e97af07145e24bd18b1242625e4c47f10ae4e4c23a4bc5830644ea59dc4c916752efe0bf924c90931cd44244bb7895606e49834baf800a03ca04dc0130956068c899809b010d2eae2559356974b092483a4ba18836162c1074b9b83462e5e2968550892701ec292849326c921be1cf81a127be4fcc437808c82ef14b40bb49c78a66271a5c7c3fd08792e0ea0281f682df100c0b781f696ff063c1074b7d8a5a4cd25bcc419041d2d8e0c781911c592d6616d80a707fa0c423e2c7c516b2062c74d4b598f8a387a2b9c57308f12d3e0c78f469693011c9bb4b4383522cfe21783ea96771b24365804b08f12cde79381911c612cc60c4819118212cbe041915d08b52cb605a82db03c20282592c4b5096642ba590c6550cb242d258dc42f08764052552c43505460c52174c14323d5048605a82df14860ba4267864f02420c44348843b0e8121d6625865918991d667b685871ec9018603080b3278e0b6c16b88890992114401f8023153247ac8d28147266e1d641aec6c908f1018605993c705b622242649323007e0a94150887500c211d4239835d0246436243ac2a1054a02cc9e382db05ae22242648451264600fc8d288750eb211e4364844715492c4671781911e492c1e25492ac9607328c32c8ca4960312a43134aef892a18b2573c4bb27b12b9601a939c95bf133416f91c695a70f54a5d4ad1896614943de4acb806a4682562c4cd007e02cc91141638a4a07140b14ab185a60ada555c03f0166008c8794a9f85a651ba1f4c32106460fa253cc327064605e20f7c5b10c4d010e02181ef1561295629693d4949f105c402c083100a0f122b2c7fb0ac9291629b92aa863300fc058915883df0c642d881ef167e53e459043cb857249ac15a431b8952508a18cc1ef28ee18a437e8a4525b2293c18d831916b22d0c16080810f4a201c1e5819103122b2c9528ade949f2d645a18b030582537c4028080948b18a43928b8f03de1c6c3928b430cca2f220f7c04303de2ac2521c4cd03c6029a4e5c4cd0151272639283e6938f03540bd49bb8cfe1a342e449afa30e49f2090c2df099e487c8d6864f061e0c44053812108160e2486c47598d96048c1b6473f8e361f8221bc6c927550e761c094a2862f177c90f41ef83de0b4c15a824914860c5c19fc30f06220e241574317867e07bc05a8317160e2bbc1ce8ae6862f0cfc0f782d3056a09241258015056e0c5c18c84570e7e0c344dd85c90cfa19fc35786a90d6e4f243168495095202a459787e503ce272c4e489af086e181c3ac8bd693770c643158629092a12a4379870301522cbc3f289c7137626bc301825716591cfe19f81ef05a60ad4124824b002a0adc5218457055e0e0c1c8873f0b621724357862d09522cbc985473f863218ac314849509521bcc0548b2f0fca271c4e48601177d0cfe16982b5002a0cfc54f80a4867f07bc52180b5067e29545838ae7052616d453c433f816a)) (q (ReplayFast.packedGroup 6 0x16c43cf831b0c5220c438d94290b1a32b253ac17d03024f6c6188a7514ee107a57cc043096e08043f4942908ba2b6c2d8807f253e0c6c3cf8257021d2b6e101820923012ade56d8c03156e06dc6f84adb95b62adc9ed8c0695b701f40ff80bf02fa06dc98585b10c521c6c1ef94fd15b52ade9ed8957261616c4315862927be520c12b8dae92af06046c48ab9156e107e9ea80d5258651dc29a9150859b2be498540d181a2402c03e82cd1b2602fc7818c3f096e1fa422e8257083e05f494f47e9902a207c872879b1639107e2d8825304ae51dc20f8628859b03448058dc9059a31ba339c4a90c5616ec2e0830a859b12dc06f82ed005e19cc22e9421102a207c872879b21b6024c9fa82c704d20fcc085828306f60c3458d8659026e1efc3f482cc8ce7010c25b867302fa01fc94f879f04ae2c5417746738b6218a4a3b84b706863e0c1298257083f285c0e0912924ed0c2e25491fd0c5a1c3434b91c509e246342a584af0b0a134a0accba5250d034606881591bfe107c22e930b102a207c872879b06163d2c55e8c488617207c3cd881521ca05f421789570616325a20fc5b116863d2c6248f0f04a6095c94f817d0ce50566068844900fa01dc05f81a9083e2d0c22e930b102a207c872879b12ae2e7c7cf8c97220a00bc9fa8ee5049a1e0c84581590e4a12a4049917d098242424abc8191066207c3cd881521ca06a4217939328524f6c4ab830d05064fd46544c39a61a12dca148093024e16149564b438b622d0c18d908a968716c40d4831b1f62094c12b8ca90ce712dc50b81c10c52455c93b441fa7b6381a09ec5b10636381a068c0d1083e19cc09e845d103e1e6c40a90e516863104a308b1c968712dc9ed8c45163b4fd49bc90da957b00bc9fa84b726f20252339d30b0ce61a269ed8d9a8ce74f6c6f8842f062a05f4a7e8abd0c520f9c30a8adb0f021dec2ca9282883f01f405f841f027b4f6c09e467198aa2c7475382ef225613047ce413d88ba10bc40f879b102a439409e867105064fd46494671861a4efc1638c930ce2423209ec043035210bc9c9845d103220cc40a90e5103a1f7422b94290ce6255c18691c3056a0a0c14e80190486003c1308329167e041407e8721027a1a2427e49578b0a12dc16382cf05a2436c04b81c1047629dc09e4673896e19ca20fc45d103220cc20f93db1be22d0c14e8305050601f405f81a9085e4e4c22e881d0fba255c8e182b50c1a0064121800f04c20ca459f80fd157a4ebc09e4b4380fa02fc217830d27b606a49c993bf059e0b4455e8b4307ce0cc41d08adb15723824898813d096a134c2c2823b0efa077c3a24adb95b6382255ec71b1872441455e8659158130e638d8c3915b71964705495780fa02fc31495070e365404a0c441fa7b636ba068c5b115b65424068831b2722095c2db929f188a0bb40d4842f12b225444ab861912ba0de43b286d12286107a9c8cf0b035210bca7d40d195b654242d8831b28ee18a40be93d501a2094c12b939128c249dc6225461897a12dc26194611e754e4638d817d085e53f418882c7272232ac261939d2a1630b29cec65919594e46017939d00ae130c9c840d18b6251dc9ea80d11e15520e224807f10ba1e842738797290653e2a84c5b1063637ea57cc257253d2b6e56d8af8a9f7316403f879f10621e843cb879d21ca4c340488127038208ec2c294291f352be6a7f807f0f421e5c224885d09ce01f405f81a90b62541ca7d95090c5253e4093930d15f154262d8807d017e541ca0c54fb8b6201f405f950700fe1e843cb844910ba06a4a7d950904ae4a7c314871b194a196464855098f421e5c273862929f2049c9868c56a9f716c403e80bf2a0e139c0d494fb04ae18a438d94f9024e016c6528659180553ee6d586290cb21c6c6d94091805e024402b9469858e0a0c1864adb95b653fc03e80bf035216c4a8394190c5203441298257273a2be60d4842f272632ac53b8af8a73b00bc02b8795102e116c273939d097a12dc82a92ab2109034617682c50fce16c431481a901a212dc7cd40d180860342a0cc629187306a421793931c122ae457cc2d524020adc8e18019001e092442694fa95b701f405f81a90b620bb4a7f8dfb0986541c314871b15b63ed4129825715f230e493bc02f273a015c273927695f3112403b8af919592b6e02185b10c52130ca84825304ae5064273845b102a207c872879b0cb2542c6168adb28d1542e224807715f2324aa0cc4c32a1630bc9ced4f9024e112403b802f261a50643ca82c700120adc15a80c9109a4e72a85c4c3089201dc57c8c9caa13010c26182c50fce0346068845b0ce7205c087cc5916520bba068c8390086037c224807709ce1a84a7c85b9024e19cc33c85a518ae00bc17791810012056408780d0aa0f4414a3786c90d8a0c1430d55019c1619646f854f98202213415c801929f153fe2d8831aa7d7130c29281cf27d52be60178a1700ae056457c54f9801e03faa79c1cb26dd41d62e59074a677154ca15936f21d209b43618845267553461ff864e96c72d8c80542d985b25342312c3270c492e9690082d5174a0adca20830d07f2473a913c1b7244d53b636486c50c3d53ae2188314a9bf13340f580a2a9b307041638096a9a30b741b654cb8316063c60c54bda1d218ec2a954b3831e31c252acca90302) (ReplayFast.packedGroup 6 0x186c0328837037a0354a2a81028ed31694830443786621894152945d0c5202043ce90e5104210dc82a90e90aa60b1c2e5830d2952186a21bc5a50ed23cf2198c62b054a11fc3108023008a01c409f861d0bc6215c21b91a706da0b4419886288c4b0a9421b80bd054a008c0a1806b005a4b4404093fb0f3a139c87286252326486416390e9012a12dc82a476981021e7c4189429069b16348344331a9520c32048caa701a2037c03e8973012202fc1988c91066202043d0881908ba16c43cb93f505061e7441090e515f24fd41418b1d0c520c5426194a928624212198c043193a0b66a3e834c812325cc55380d1163632448f8812727f602043ce90e50f421e5c40c845d0b6202449fa828310422be4198862905b212bc26190850bbe19243b4861a95f3115c242930720a90cc62d8828301021e74872862906620b6686d82d9058e0c3411a830e866312bc26190850bbe192430d86ef0d4e1c9a16cc4e721b60b1c57c830d04520c3a048d3f5050610dc27381a9085e517418681012726024416383310382436c874823b0986166482a82d921092c6e0ff8973154e010c06880df069a327258cc45d162b16c43144af997ae0a8c21a830d29b208ea33acca70b0e32b21a6d3fb01021e8440c845d0d421e5c8f893f506160dec1a68675021d2b5e25484f90aa21c3495c4ad5854a04ea55bc527035653ba554c1a9085e0902553c0d114bb1f8c6fd4a5b838a3612524c0810f422064940497381a21f8a16cc4c50bbe0b6420492ca906f0404a2a945d25f50b662ef82d90c991f8e04087a110321aee1a1845c8d1312d470746718b6248522d2c0810f42206422e879f10621e7441090e527f626c4a14426784ce1694412430b810251f4a27415987e61f8a087c4ed106e04da068c10f01a20b0c7d4410f81a2043c15282c302b20c2c0c7930b0b624b647d2430b85863c241528023017a25cc96884bd096e3e420accaa7155205646c7818f261616c455b862a82b3008c344410f81a20b0c6d68159031e043a0acc0d1058636b40ac810f80864c2c2d8862b095201fc3cf8f9b096e043a0acc2c3075605f40c4804302b216c42dd85c108ba206440b8833061619c4783430b896e043c35d82ef14ba296c18546bb8d7629241854159808651dc314862b095231645938f9b16523c2c5958eab005e12dc06a912b02f244a406c92c305de0e940e090c3102e4604049845b024e43942739457020220bc07f87030d6650a400587270b0a056255bc4a91b5d29d626091808e8b05f4a084673873e18b43908b18883f092c08b939a827b504431540d181a204f43a2841f0ce640424bcc5b115a519ce9ed909a883f107c805867302fa4c2c03f85b10f3e18a441894290b1a405438c900c8ce7403422484a912f219cc0c0885d261601fc27385b10f3e51dc41893970a9525e6254852d0c5616c422e8819106650a42c2858d14c6153a339c4a915ae2b54339441f854a008c224841f02fa06740db885d261601fc27385b10f3a1e7c31490e5104220c438d83df07c20c3416390e912f22adc081801300e211fc82a4979896e50a404b858d03863bda20fc2a5004611244bc93db083e2174985807f09ce16c43ce87a10c52208440c871b14ea53e455bd1730c42186c23f85cb2731107e0c0841e92f34f6c4bc930b00fe16c43cf862910621c6c8d8942892f306044bc4a7581aa117422d85b109ce51dc314817913f30f5c0824979a7b612dc1528979102a20648728833285216341018097058e508ca378ef692f307fc22e845b0b62139ca3b862927aa1c6ca7c8eab1dee095c2c691730b421884032897892af11fc2394745827a03444ab8745202126c6a5e933a8e8b115c4d88b9d173e3d2c0d480bd028610bc11b824114ea4f6c18882d105aa222c09481df13f2447c2cc87450e361dea53ac143004601cc992806a936326c47aa4a6185a2470a4f8c53327a926c625b8023035202f40a1842f046e09040e08585285220c4417881721ca116c04b84e7058e4c4407f4957854a255c80584b71e4a25ce01180bd02860c3c03582c7005a02543d5879f102e01fc22d817d09ce48224abc2a502760b369ed8f50827b034406f82cd12ae04f46e7495792ae2be48054957854a11244ab930b10ba16c4273831b28ee18a49ea8daf04b6095c4d8831507ba25ca4d8c9b107c20f644f882b900ca51024d8d4f900ca26c24abc17d27b6255a166c0d11bfe008c15282cd1b262abc5568689817a050c035919306290b36152813b0d1103460688a61059a402c63a8dcf16ba2d7c25b8b1514ab4c2c03f929f0f3e095c17742cd94c201f406881ff017e29d452a8c971f3e0b340c0924c94ab295425b930b00fe16c43ce87a121ca1e5c18d8b1d1951295658a8a5494eb298406880df027b29d409e930a94eb0604a474a6181a229d4805807d03fe02fc57c84b714c24c2c03f85b10f3a1e843cf862921ca1e5c4188b1d285231c42c68a638e324052530c17d162a29845318ab729652c5625b820115b6134a57ccaf9261616c431584a91b952be65568aaf02fa372c55bc4a90ce719cca39862a94eb01f40ff80bf156e29d457c93db19252be62248af9261601fc42e929f0b621e8427382830c521e5c18a930d07be0f7489a4af982fa06049ed841f9dc22e545c8841e94eb2be453a930b00fe)))) (q (q (q (ReplayFast.packedGroup 6 0x28fe2cf90870b161cac50e8a3e85630ac42f7806b06aa2c3a5d2ce79007e02cc05081c1174a457c5ca8ede974b00fc05980a5099a42025cac1e903ce222c059830e97271254967438b871601aa5c8c4a30a9d03be0c6832b01dd098e195826296bf064419594a101052d762668b48968713348fc4aa188aa125c3168aa10c552cc6395858b10971f2c42585669653206422c4b27807e02cc169933f056a0284241800f23112c6e32f8d5c9623346c0c18cf495f306147614aeb8e1a1c7ca624aaf9cbe062470f4aad95324d0a555c81716312a9e0c58342954b06047704a498a4e12a42c88a48953b048c23c415f819a057a54dc5c90d6e1ad4a204687816648bc3438457267e120a52ec6550cbe3ee24bdc03f016601bc007872385a60ad2343c2d30d0d04fe09f806c8d0f25ec22b80b3007e02948df87230cfa1a1c2e4886494ab2bac1618af294931c64597497b85a625ec05982a500e600fca0280a092f70b4c05982a500e62aac4bd4723807e02cc0508ab1056a100c00793d68e231c44391497b807e02cc050838b8626045c1c5814e92e745fc11b4297a9960a5c60948579b36063c6e540d789e2035c07f483b988a06046184837966230a40c28c188ed31eac3d688170f2e1d1691c845c8ce700bc9844131a71605e2072c2d508760c42070c65f20290246070909b01ca038404881310952115c96c85b126161d140c58191030a3ca43398e9c8e8b12a471a818f030239843398e20826304ec09884a91076404219ad01d05b3196480a4131895204ec7308a490586391a072c09101c204c484184b700860bb47428ca11766039452a819104cf4f6c808413b836210bc39283eb06361ed409d41319bfe038607080910262099c16c83351d0241fc04087a1103211742d8879f106201f4a148f51031646c4a2e81bf0ed211fc4de43359d0241fc7a8818b23164c2c3cf85b1106250a48d8945d06690d2e71282c31c510b66133809106960b6221bcb6302790d2e9ed92d90b624c2c0c58b1085b312a4133813101220b64524434193d6096450742d9895218ac2d8845d103220cc254930b27b60b64a14862d0e320bbc1618e290b1a4052177ce3d031e3892133c0e10122099c15280bd15aa0cd404087a110323e94177845c866b40341618fa485df2a944b7833504b225ea133c0e1026202441338ad5017a0a94552830f25b20cd416385b108ba205440f90e50f4e50948748f8125e611fc800426781c204c404887e309522b5405e82a50c562a9418785b1066a0b1c22e8815103e43943d3826685b3402c1618e4084cf43a472182c325e611fc72d4131826237ea126c4b109a504c604892d90b62117440f87a727b6093409888572615093604880e127b64b642d8845d103e1e9c2e085bb04ce0b64041817d032206145568aaf1afe47f412642d99b920b0c6d642678b8216ec54d8a9d05de359c8fe808302fa06246af824d81b202f494982cf05a22a941b6413185de0202072c44901024fec3d080e52819038607080810f42206422e85b104ce04c4126826701c202043d0881908ba4fec048844905da039473c426781c2010c176824d04ce1f8c64e426781021e8440c845d27f6112407282d8849b038452e40e58d4202043d087970f3a01dc13340e186961d1417680e501c2402c0c8930b049a16c4098d2d919250386072834b0e8a4f6c1768c93049a0614770817d1726010c9ef94f70c5642342d884c301c21172072c34b01221d14176813101ca0d0421b87e998e20b0c62c4437805e09349958b36868312a41a0813d052f532c0c88c3e81cb10dc64e804305da039421d8297049b11241264297896e0bb40be818503223b0c14b9015285219642c3901b202e480429981db003205d221bc341095204f40c88c6e868312a425b8043027a18ac0c885b108ba2d540704131869602443a2807d086e02fc1a0843727b612dc22482ed0fd2117422d85b1026218ac0be93df0f8910de21780e506834f6c224834110ba01fc985879d0f3e16c4872882110625174a148cad1362196464492ab19550d060be818518624f7ca7b862d19561c6c9ce40e5889201dc017834102fa10dc22d80e901ca4c34a0d8795058e002412182b48e8b1d146f884a927b620ec80547458e8a20dc4b98dcb058636ba4b9c85706870d0c9854857831606446c948378e8a20dc6fd483b832204f241bc4a9027a07fc1768185032235fc2968837095e20ec6e34837955e2ab4254862b0c5a16c42dd85c10e321c3422e8697202a206406d88332406134c0ed85871b991d169ed8dfa869702443a24341896e4a7c03f82830f3a0c3487294cc852f20c44198837102e1e5c1a0834b08ba4fd412b82968e8b1d147404837a75620c23a2d3db1cba0b0c7214625895218a49fe87450a9d0bbe9ed8d670586358a133d1f1005e4fd41bd882d04a2099a126d30b10ba04c603f87a10f2e1e743508077005e4a7c986882d04ae04c2070c02f089201dc40f88170f360bbc98693f5049a03843c541318262099a21bc02f102a207c40c90e50f3620cc61c40d18a5a06c49ee409181a202449bb92d921350cc690b83ca8123024455380d112e64ddc3128331086e20dc3b4900b169e020c3ce905521ca43a41639292906f10dc1988625054a008c03e808127f61e7427388210ed241542a985cb0c3a) (ReplayFast.packedGroup 6 0x1ab65558585274d02ce03b8f270e462a7c1218e9b0f8a1ab2030c0610002315c6818f0925b6390a030c0610fca02ca356c0cd0d591fee29494e08fcb1f940af87fa907f196467c47fba4b63d523f2c15f0fca057c92d8d448fcb4b6c92d8e848f0b07149b28525109502ce059868780023272059c0b3052f00045f740b380c202cc14b800118850a86266933c852f0a5c15080010caa30849998634852f000414b807f0f3e20c431ac0012976327c2668527258d159e2e184608543170c18d40b380023242030c00100c2314471f8f0525b633fa030c0b31a4201847988e2b09520a8421bd3db1e410ea65b3838ba6ea0ba681682e907520e2c21b8d3489cb117427285b107b218a2272c45d08b616c42738629109a041221bc4371e8e113601a8ab10e462a7c00c800f154a4c2c03f85b10f4218a43cb881907b2472a21bc03520162d3c9d687a10f2e206422e85b105a62ac43918019002a003c432862901521bcc3f291ca87530ba481683a927b600d421b8afb24da04ac7a54437a016037c0678d34825712a4391862b0032092c31685b10b821c3422e940b0d2e205427884e51042141c57340cf806a12ec22580770086063c42e807f26161e743d085b70b664384410879728ca2b9c02a80570d821354a1f812b04a220fc4218783019e1e121d4c00118822fb41d483c7a7b6402a1d4c18f05864eb43d288070952000455883950c5a1bf438c83c90832326a174c2e907163d1c69b92db1cf10e2e0008c9285d340b417493db0952402c1c58e2d054233b21c5d00b095200d421b8ccd031a0cac55883950c5a1bf438c93091a7e1e5420c8803078d0ba60008c1b17da4f6c254900b05430b0c391862b048616c45af429b82d206f2140c00118ad091e06a8bd8842b173c123844c82bf0a4ca3f40b3800231ea030d2db1cd10006000806126462ee2030c0b3000200fc0af8b8d0d0a018416980a103ae2ac41d494090cbe2ef2030c0b3000200fc03094d51769057e9ba8001151a08540af8655016600fc03094d500022d0c5e5421580022c8c2aa815f016600fc000836506d60b4c05081f70caa00fc05982d301420184a6a800116122ac41cf816916c2063c161895282bf2e34000406180021a1c5b540018d0e00fc991800100c204fc5b7406180c20004059932302be4f94833415f8d0e02cc991922f205101860008061050104769ba8cf680c3057c08e80012646428c030829b02be4c8c234811d108e08540008f571de216240c091768537000414d406180c20a840afc15f00020a0699193751a8d057e03080b3007e5354140800126463eac000932305d23a1c991815f16863d920afd18b0f3a4384059803f26460e2c8fc82d3099a028477d81c102be0e54558438b816600fc99194df21450ba6000932305d239f471b94bb10621e7c040807f058606047318a9f1c450ba6059803f00c25354000932305d23d347b4838b05860b4c79594090cbe3db21c5c00105d2000499180b3007e0b4c05081c122be2e5474f42e98536462c3cf883129750a6e991908480c300043439323207d0006000803f00c204fe2278025234901863438b6880034dd414d8215000204740309063053608540008061027e34b2150c03f089e272209fc29b042a0004030813f05420ba479e433783124eb2174c0611db2001e2c4800685430a6c10a800100c24152003c525038a060403b84bf22c201fc003879d0ff62b4431a8566827f0a6c011803f01aa04fc2278996842b04740118061007e02cc59682e9243a222c1508215066d000614d811d016600fc1c594d50002428432a829b023a4204000c38b000225ec32a8d3492f702cc01f94d51a89047605984cd16922b141a99336800328fc1c580b3007e535414d80011eaa19547a240018aaa00fc05982d329aa4c8c011811d088e00648fc89810b9a00042cd897b20fd000654c934d02fa195480580010f3a4eb47cc400180023b7a4c0c555161e166c841858912f618ec4c04b0f95324d340be908315b34014a5d4a9989ee489a51fc38b007e113c14d89c9804603544cbc01f007e02cc1698249268d25ee2c48996827f02cc01f80d5004604fc05280a109364b944bd4001a1c22084000933087170a6c01f80b305a60284011811d049225ec1c58403056d25ee0599344871702cc01f813f014a1334050802300c24f5c0fb8483054a2a6209fc02300c200fc05982d705b62ab4152888b090604fa14dc29b267e48c4169828109062b644bd42b1885e2722140c0b327ca0094227803f165a4c8c16980a115b207740eb806b21c6092400f828101ba1a4c2f4429ba6ea0a6c99f8c391a690a6e14d933f18263e6414dc29b05621954059922f20a90ac614d8655053612ec58782c30d0e00fc059900b05a6029405084cd03820e2c01280b3007e029426680a108d24cfc99182b11e8a42042e69409147d0e2e8188f2d1cce51bca048ecb206e4d942928b3085372c3c161933f0d0e02cc14d838b23f20b4c91784cd1e82401ca378bb2871740cc9f2905a853702cc01f933f21060b4c05284cd014211a4593802507160a8414d91ff1eaa2ece5d9918b00fe06047104b0f961e4cfc5eb8c398caa3512609c6551f512f5e99f8b0f05a6195401f80b3014a13347aa808117671e7c4188ba5a9764282587cd3505a62e92000c0012341)) (q (ReplayFast.packedGroup 6 0x69c8cb4adb898a011423a94f100dd2b463d5882329792b1e27b8ab6958b076c9014aa78996522a54cc089001e0f2a298c52f0a62132c39a862d0c56192438993729123224437f4a9789524b124e5c03f139516b613c85ad0bd92a160e1936e93f306dc06a89f916f92a0e000809094d709e400f4777871a1aa43bb86e094ab295416082bf1ef929567dd82c31edd294e577864e94170af45054119822e04640514a51a13e161c83f4a4985ca45b251fd35d29c50cd680a865f066927260528407014526e625492ce89c7069c982411f83120b0404140dd89c6047c06e4975805e52e24b8c97505ee25c24d4c04b099211d24cbc7cb02c1217625b90da909b008c885484b832a4c0a41dc3d509a5202626591c68fd306b49f743a983320ea23f3c4a927811f56155806a8cf312942e1847b08c918ee16391be8c6b0cac4f44633a61602040be93ec8ba312942e186268acf113c01491a4840301f425b8051017e08042b384d315b601fa2e7c4ab26d10c96192832329310d7e1ad835f06460c9c0b9938b14f116e69c6879c8acf12dc3ce87a121ca1e5c58e45578f3e205c3cd927089db129423d856689cb12a491544d983022b6225dc7d509a51136192832708a249221f4c03f027d0ea62968a78871703fc1c281048697170458343438526016a16cc1811d7d0b1606a83a317b105763c0877d0db61ce41b641338d6e1a5a095c72b135101869ba80010166310c059806101be04ac099815d05b20b1432a83431e52129432c862d0e363daa1a1c2c31e1d0b660598f4b02be3c1a0aec133016633d432a8cec8267496c095c0b3026604ac32a8f54825704cc059806102560b646788f3105a651bc03b80350976112c55887230032090c00784e5102a207c41087830f4e1e6ca6d807f21f6196431982830f7a508c0ae8ea085b304ac05982d906863c941618f0a868702cc67742d9826602cc03080df058a33ba095d3db026602cc03080df05b20b140958f2105863c12095ca5506860b0c578812a86872ba409542c580ee00d425d844b05890b665418a85025633a2162d14501021e743d0879f10421e5c41894db15ce01542698633021a0dec3de813709b2155c3df91370a1504ce0598aff07163c1a059d3750165033e2528464816702cc0678061000204cc92d834b0caa32a214bc1b70aa104ce00080cf192102ce05980cf000231f403080cf016618d425d8001052e04cc3f482d328de2ac4391883b0032003c03f915d09c904ce0008631109902ce0678001026602cc5f782c5095219549ed834318e90b1625d82c50caa31fa162d1790b1a162432a8cb5149232ba059c001019e04cc25480b3058a0d0c9ed84a905b218b21a1c18f058604f462842c5895200045298a5117d21c8c315801d049616c42e091fd15a646342668bf281670004067813309760a5c05982c505d34f6c63642c5a2f216342c493db202a292463940b3831e020c3cf8831068602ca14bc0cf052d0a6e2e0940e826718d4067d37500c204cc067865505360ba484d429ba4b6033a0b1c6552079033e067813302c60a6c9ed82d328de3b3c0c0807f0cb21e848248797257a508a14dc1330976033c0b18035058a3fec0c7807f0f3a1e843cf82d3156220843cb88311f1a536c02a84d3058618ec10389b905362762162c0cf095218b438c86592081058e69184a90c5a1c6432c8d288267033c03080010752496c69a8ab10e460e540998f9b02be420a099c4a508d2488416285c70056113c27b940b231a13340b181332015058e01a818f00fe1e743d090e110421e5c56580552122049c0b190bf1dc90d2e234936c85d311a4000936c826706dc39283e902650b1658f815f173d04ce252844f036e1c9427b9185255e12742a840cfa6ea018406f82ed019e0eac174865502660d2c3f293bd058a205c3f3845b08ba20e440486a10b7219e42764133806a04cc1698ab10e462a7c00c800f09ca207c3cd80570cb20a0ca118d5085d3033c22b806105d24f6c22640cf80c2033c32a85cf06964ef43cf807f031e3e147c18b13162e04aa2e7c061019e3504099c45709521aec40f879b29ba196409392d905a61c8c8df824b0c5a2a6c38c8a970255033e22b80350976112c176900b05d2063c42e807f26161e743d086a110421e5c565946500ae01542e885cf0266033c41242e995120ba468048438d42210a3f2c0810f3e4ef2067c45700c2037c1c580cf15110ea61d48f888c6b000462a8a6b071501869ba806085df2ca43d040b38002327431a8c7a80c3000403080b305de39047838c5525b63402177cd0300023c2425d82ef182a18c43f2884c85df4b6c9de8e450f3e205c03f845d29fe0bba059c06108ae0004059838b14d62bfc56392db151102ce42580b300c200045f78035199e04b4a108d41130319644bdc5b125163522425ccef0167018425d8631000202cc1a5884d0586212a426d179193a2c0c2c48a49193d212e3f28c1f27b630623f2c18b261619642d88aa70fd25174656434b80ee112c01a92db277a1e7c40b808124e2116c22e87930f2e16dc129882110661e0c57394bb0223044442140b380c20004621834b058602ca1a5c03500ee112c8a293fb01021e743d08797103238bc951882c816702cc1a593db1c6102ce01a84bb089602cc3f2872505b31c6416c47e58c4a) (ReplayFast.packedGroup 6 0xaa40318084829f01247628425086208cc1ed83cf070a054c4a9814f13ae0216042827f239e2cac5a282bf151d053e1c282331d8a053c4a9876f084a09e2024c233070a053c7628e470092254e9ed8ec484df1724a5a846280933b1407b80f9084a08cc1ed83cf070a0c844a98965070a03dc07c8ec512ba0f6c1e783211a822eb48e78049293e09ba4a9c2331f6201946a08bad0092527c4a949659d8a1dbc212823304f31bec1c2832102a62eb490782790c3e27ec84d46fb9d8a1b141e786fb25f5257e1ff874084f70fec13d93d28f8b125c31646058f8a336c668817f19e1091e2668604809352dc12381f323fe127424f8048810b0084042495d845e437a3bcc3fd07f6441237dc42504fe473a154c27f0551056e7dd815b239d0cce199827f1f750cce1ee877884ff092415c42799d8a0ccc07b80f9079e0f7419086c9239e09e44ae86fb238a09fa4aec49f003d256e22288d987f60ada0adc57d0d8a1b2c4b28ae3179e056c46c43699d8a0f74314404980920da23adcbe51a220a4c67d415b92ba25a40ad895b0eb6257a4b4c9890eb626124aec9670eb625aa46cc95d130e056c4b4436986c20da49e980a490a3259484c4467894a119a302c049014509be467826e8bff21442c745f791b2007a0b9c5f702e627522fbc5ff136617dc4da45ff8bfe18144e95105807e0282876c63d27a143ae25291e88ddb1d4437650df80c6054a449cf310b1240ba376c6cf11261bb24cac4ad0c4d264e5e88f5092db125424c857e92cb264c4ca896d0ab625926a5cd4b201d26562ae855f132909ee1fd827b239d2946528909883e708740f950bf9bc202446654af9892e127c2a549b7936e42fc57c8aaea17f26dc68c4ceb99ee018467550178ac6516a762d2430d6e1acc31449939336264c2b189669d3b4ed423984c7088d2c4674e8b1119b93a7680b8ec5031e3a7280bc18903023ca2803c6c50d8e1de20f9c3fd03e53eee36383ff239d07ce09881f29f6308cc0a949d780ca433a301c5b10c02180a4dbc9b719a2061c66d49b783222aba3a4c749140505ce4eb85f9136d04c6098817284ff09e413f460391f2180c4a14f9f84924bd213fc27f04e52d6e5478b5b031e2c127c2c6f327913df61be90ea84e703e4a64426f84e609ba6e6c52512a92b760a18adc95b72b6c6e641ed8a2a07b44e34f658b3e1c645554037896e11243c2872b006d29d60e58a749e9b10243f04107807612f40834f4189564d5c787c00f2401022601080ab01113bee25b881510324394410883326de50ac2ae84d29df31fdc3254eed85aa0ada137c26f003d13fe2a084fe87eb18f43a783f50da2224c3984ee18952149c38c8a970a9e139c0be94e89d7f09c4175478b863a0c7c3c542cba2420b2a750c4cf09413a7e38c85d09d3712a49194d87a9363a647768d868d271be41e542958ada3ddc14a8c588adb15b47f7828d195115b6147829318c914762b6851c8d1b1a4c346853886274f2c1894e638396070c77c4e618c62432272dc2591f51391e0d98af09c830d841a982a89c7f073c50b4e3d889e4dc42504e2ba6e251da714d4e926161e7c5118e28906b4dbc41a824c9c5320c41264e21a4c6154a609c4cb258d2d3e25294c0912f00ac9ae84648f9b1024a3646eb830222543ce94388c8302dc24244938076371a106d493150904be01a8b4e806f070c25b80cd02fe16249b2889509261e1486f87cd0f9e1bac1fa86410f5e08349e8931b025e00dc44b4a238f3a20848728c131361288640b92728e0b0e0ca5547018e0219ac38249e1883a450c9b349df93be28844f08563144d277e51189df0ab6278a511c55d0abe288a6e6c04508fa009492b806f225e53c49da4dc7a97620d498d4b61895a2d82585c44b1615359e01491970a0a06bc0624d63815648126afc04b278e467c0634a3f894a28fa563c4a3158d3546012847d008a01c2691c28d052b0a547d44d1b8316397a5e4c1c517912c762518b1c962f12b458b4b1389522c4a059c1ff01652a862278aa0807b072401e4d0181aa4d82092c4ad2939010602081248137002c04d4a4d86fa29320dbc1b7292121ee99a887a8e8b1e5c40c874499ff1eac3cf92fe999b204403f4c73a1ca2a12628c52d005613dca72912d043e479a620d0e510424cea61cc03b0e6a132c083c64f0c920b1c2e58106983712e42928a4712aa1e7460ac55d27e52f269b2858902fe04b499349c7808a2f220f6c1ed074a271a4e5c2e503d6272a609c79d0f42208440c8bd98aa617d422e4bd7937240525e5c021232d2ee61468056869716ec1a54bb3805219e25cfc71927fa2c4a5cac28d27e9011e8d6804705be2d64a574b7da35a012c88a4b6f8f2e206493793f482db05b415c4b69a1da4fd2053c4cf014d2d8604484a1001e494c15c48139026002c33c4b4f89625112503c6490812281a053d19d05ca005400b84a1014e494c15d4b4989864daa5a1c143035208da598c015001e01ba3a9c3ef0ea50bbe1778082965b12b45874add80462b72594c02f289928762c5872b12ce28744cd4b27a3fa4f32162c53705892c8e8fe8ad692ab25549504b1f815651ea58ec02501aa067c27b934d13f327e48d94b17834600a40464b138e324b9a587c19526092c262d8834495ff4ff42a74afb8a661144a694af1804e465a574c02715cf))) (q (q (ReplayFast.packedGroup 6 0x120a68cc6630cba42f268bc44f208133ee227801108a6006c0a192ee840b129471e41358216081409a46bd821a0dfc8a486bc92af01144ab4ce783224eb266dc52d09c9334640c883304992f9625c803b0396024c990913a979f04048d580fc975b10ec05f4b378cbe3faa448cb371122063c0c68cd0944b09f44398648871f0e3c513874f144928a680a82c11fd50e3e3aa87631451033e56d80ce85670acc0bc416f871e05ba5c8c3fb060e08be1179168966f2cdc6784b8f86a60d541a8835906ae4f8a448c8911a363462448cb3719cd1ffe7f387c79bfe0004650475f8ebe0bfc20e42a982d2100c154425b8c02096c0fc466f8ffe224212ac60704aa07e2285c37f0ea204349db87bf0f8e44dc443850b0cde1af2460cd41030a3a02054d32901511a3e347867f02aa2e4428140ed81da03a446048e1919a234c12c88e08dab44fc36a4b6fa2e22e3a13ec64904fa193a5abc2c30101225e252889696ab16b42f68455003d2d4e383862696a312a426793f7238a47f4750427186963a820b7c27102dd2ca62cb934095ff2bac5894acf80720faa226c4a3298213bc27a94e3008a11f4012849d0a561fec2268acf0d2d2bae14d928a83bb0774a6b4185830a064476093db15d52bde0e088348ff71b2c36484708b8b1feca004475a31a0d2c18d4461894614a429585c508c213d424e91fd0bba16bc00a847495d706147754ae386ae0d4c0fd49f98056128c27b89f8869712741a54adba6e2304a55ec49714d729ac3164aa38e0e1c4c8e24a6b8e1e1c848e24a4784920b8415a4a4192a64a024fac4cf05ca0ad415b8015003a02a492988668d6f0a3435b49d7815a1fa24eac1a10b01274e23d84ef271d190e13686430d85065e0cb91569393207c3cd881521ca2af21a0d455068126d601a80570bfa536a4d9c4cb259a20524c4d00b061631bc0008dc9061631bc4c4901126a6345c04785f325f202447fc49978cc63efa4c4c95b2019261e5c9918c930b009456d430ba01a0c2c808895b8cbe2f5a185c30b24b63fe23a2c2e51abd0c2e80687451a2e0c2c807895b1062205c35d4969891651c24adc4b309a616142c39015110b1c64312430b861637243a28d1709522214792919b0b26149c2838ee124664054411865920261394a219000910b07fc3a28d1700a226144ad8e5d029a04b40c588bf201a53a444284e712d126163a28d1702fa53a403f84e70f3e20c49de94bb2002403c228900d12d32a5c3f390150cb2404a4adc7451a2e0c2c6e48b5716a640342548885099a46ec2938ec1030253a42738aeb0aa1221625481ff0e8a345c80784d929763b04418852d1eca48ca3a2c30b110a3722185c95b1f7e0c2c01784b70e8a205440f881921ca1e6c4198093012a4c349fa9429058e0a0c1038f2501760c3a4b2c45d12bb16c4212495b92a61d1622e85b106161096256862a8617345c18584250e8a3efc4a9845b01d2506c17891f08e8b345c017808f012248b47c044259a2e4034017830b26563c942128ec1096e53a48bb84e70b0a12a49dd4425805e12dc0478185148e4a7c3ce87a121ca02543a282f501223efa185c95d1d820c2c0e18181249d0c2e4ae8ec116aa2d44185900d12b61eb44199427084a50a480787950b0a149c74d495d96aa2d441858e5d201a00bc25b94e50382024c3d6895b96de3e024a9c02f096e52fa46cc4e10ae214e2442d00d095a22147608bab034614b40068011011605d404f84a0910b1e1c72e86bf18de4dd47df84ad00f6055c0668885200223641468f8091b32c2c1218899866218b2442c1570f0e397435f8c6f095a114426482a1231a403c2958bc9153202b4792488383362bc2433c4ad0941214642a9426909b509c0e78525019a265c3d54841902a20649f388330b0a093241ecaa316762bda3dac2bf1e111dbe2c88ee08ec300bc5b787ad28391d764e481f68e9b49149fa404f809e179c23a45098cba1424a6d46fb8d62137428046bf895a022235bc02f27ea1ea48804047899e011a2a6d29b261d111601a94c300ad109625b8b288847122ca1b44218b3620242d043f781ce04dc442945887cb0fe43ba83d308810f6e34e901710821af20b7c40702dd0e762a1859c870b0f6c1ce43698ac60fdc80b86bf107a2262199c76d07ba10fa193c3dd0ee610fa09cc10d02710aa61ec937e84ff4534316427b83721c9457f427983724fba13bc54109f908ce2d8928a843b439c4ba41f380961324433415b815e14120a9c883010105464fa8a050e9a1d743b08a40829f0c84193884c81f30c8c190843307c903de017942080bb0174867805d070a01240a9408583023bda024cec50866108c10e805d00920f6c1e783dd070a0544a5b827f02b501761b4838500ba050c89c405d80923b1402e86fb079e0cca02fd16708b101761c28369227203dc07c805d0df63b141e783dd0642256c210805f010a187ca7691cf0f8a483c53540859d8a0f3c1c283dd07b60da4024805d2272075407c80f712b600040f98065061e0ae42a6801d04ee09ec7dd86cb0afa214202fcec506d20f7435b805f0b5652d4316405f879e0ae202ec3690d6e3b141e783dd070a1ed407b862d00ba017c24b801f11b216ac22282a529690126762823300924f6c2d0406387f60c1c2224049829e0124762842508620f6c1e7838512a6) (ReplayFast.packedGroup 6 0x2ef445e80170936190c9e788a5068e0c0c1fd8ebf0e6223dc0514619917601243a788b90dbe186445645ed9142126c2f6827d1a1219222f6caa10bda0e2445d801d0eda29aa2f6c4550936114418185ec99370d6c21e49459fa23f9c2e68fe891ef15542ad8c9b11611f5e42f86390fad17f62fe88f70c0e25125aac55f113d09f600880170936006c228827d16aa1922099c45508a60c8409949438d8a1b1c3bd46018c0217d42fd89428dab158c6a546158c2a1b522f6c64d04ea17b4684c611115917c622a84510be1334624f84530936114428b851b024615fa64dc45308a2048c28f48bb977622ea49dc55d12751d7e1ba83ed07621d7a594c3ed07621072100c1ff04011f7e0a787de924b1614492438783622ca2199c3ff06650c9e1c3832698730dc48aa4aaf808a3a721c2c185155d086610c838497b726247df404f898e013a5dec3ff22492eee37e87c4973f003c9be415da66a05725afc4bd187114c624c85308403023c1004abf85862d7a54dd4ed23ed244e2548b9e918f16ac54d4523897e148a1d4c3a9244911060e78e98879f0e041fc83cf08811cbe22784530e5d03b6076891301ce231a492cabf0eaa24925d3cabf12412dc614b804896671ac4560c44f08a613f255fc7670eae24fa0fcc76703f12af600e894087bb0f748884aa189360feca684603892e004404642f98c060be253dc44f08a2121213bc6b104ed29ae21f894187a60ae247fc01d1e9e23fc21f490f803a0ad247fc3f9057518064a28601128123ee36386ef23891b5622a844f0da906de0db8aa091f324c430388f2836f0124227849b036e2d9c9fb865916e123d695990e88e2316148bc41b7a83e06da309c01d05710a5e14b87570eca251a14bc9250e9e248a0fcc765127906de24b801d08a607e2034c1cb26250126228906900d2352422790410c26012480a818f092e04f2024c0491eb201a46a49087283e127c24b849b0e22345c84f8bbd052e06dc273858519a2116a388c44f2082125c388818b02791c469ed8e90852f127c24b845508a6427c5de8bbb0e220a5a420d0e5104252f22fec5fb0bfa23e236ac6a90b9117c613a85f08d6f22dc31c88bc80d301a435b8ba71752125c22a801d093618ac31686af23de485c39346b7802201a450c908e8c2701247ac43498656442217cc8f50c0e250a034c049089e00440348feb26fa4d4c05782f91e72320c6f083491cde123476a8bab20910d263c3904885f301a47f5801126fa02bc9a9845105f2184c6f68c0f006a0d2440f879b261235e43c38e0a8c2701a47f5935300224df405782f908a212dc3098c8f0692205440f881921ca1e6c4198145261a081c269461380d23fac9a9801126fa02bc17c83490076371c24f849b102a207c40c884121ca1e6c4198cb326de093410394dc8693125c94042f98092125c6cc9281009211447a1849f09363bec4208f66846308c447f83b3121d08c61d783ad11f501a632e8069283e125c00e8453154207e6315862d242e4542034c49b00d1012624b80491a2e0be47f581f9046202b405b8abf1582303c55e8db3202a0a3415e9279270508c6118804908a207e466580b117ee0be469f8d3309623fac24d8d0921fa1e4c410865d28ca49ac6ae41f98462352430982f91fd608c468b8497069229040fc43498d6e345c02480b70c260d2417c8feb092e290465b46b79a2e125c24d92cd102a4a02309c34905f23fac11880490936114482f8d3f212e02dc64d8fa3051a11121a4c2f91fd60d2435b865d1f450d2617c8feb0462012432e8c9b016e34fa17cc2311a2e012424b80bb016a34fc6658349250108c611882f9011e345c04885f3154117e694f8e210bf24c2a118c61305f23fac68b849f092e115422990870cea05f434d84e7046206140c8909f14f22ef480a87110aa11a6e22d93fb102a0bc49f842319a2e0be430990870cea05f411880110036139c07f8e888ceb38a403f423180fa0be404780490182114c2288143286608c4112821b00ca006c24f8175093615ec00e8011002e24a449588eb0bee15740c28e948c27114483442f99a2e0124008801b08a2184c7f582f91f2e37b497f82bf01621e943d08c8f0fba1e5c9fd828d24be2ee427381270006097419480eb020639da17cc6131fd6345c02484971c0602c433a8fa3166a2ccc62e82f914d628a233acd170092380c05886131fd6115400b849b253a0afc64d8a7d14f64b8425885b10cba45e49548cb7229e19d2309c07d1a2e01242278451017a02d460790bf1bda36cc284c03524590be6331828981024b849fd92b70f3a1a8414488210a11012668b8aa105f217cc0248feb012200449be8d4886931144699849f09363bec4208d5685f301247f58017093643d2024c011009246dc84f4049809235220fcc4511a66323c903907080d70a345854069a7ee2f6a024c049089e114424288ac8093421c22890691abe22b40ff849700d6012445c861322e6189a024c8ad03fe357c68b806b00d222840a481410be60d2434d82c105f207e44558049114d1a6e258849f092e115424d93fb22f2139c84f85850a922ef45dd92a686930afca0f85a50cba380c5de92eb215501ae45680510be6004400b806b1136185c30c8611116a22e445b865d0d360dfc368887d10be1b0c1a486d49abf22b468dc451089e)) (q (ReplayFast.packedGroup 6 0x4cd41be411b82260174495891b0ece012424b845508a6046c49987810266189c30a86a911e61ba41ba891707622ca440688290e0104ce08d811300ba24ac48d876700921e0424b82ff04aa23ca08dd41f0226246c02e892b0ece012499a8aa28227017449581130266507c08d4133926a018c089805d1256021c00e8011002e006c3aa80490ee624c438d813306420d441ad8911045e10f41b988c503fe088411488eb0bee042c1fb4133926a04cc11c890b05e2240211cc11300c60174495875500921c6c3b9893106d208e41c4833304b508e6089805d12561d540248773047104ce089893500ba24ac3aa80490ee6018c099836904fa08e647c823886d3115422886310c724324497427d8eaa01243b9893106660e2422a84530936096c38b93f71699096e1fd8931010e2e4421e88c504420dfc36b88eb10fa157c8b794748267044c49a805d12561d54024849b00c6242c327863d169a2a8a031c063010d046e3b688fb00921a9c3b1893080c70c1c487405d80c6096c498827d126a1d3c024813306f20dfc1b9891b118a24443ba872f00ba24cc493811b022e24a41b488ea826724c449a874f00920ccc043813312360c2411a8775071224cc34c86e70da221f443f916f10521d2c48583fb087a0eac37f4133926224d43a78049066610343bd8133110e1e3c1c683ab07221c144884391877224021c6c3ef0e9e107417e89008667115422885f30bf6454c497427d84b624c4031827d0ed61f1213ec08700921d9448d8309046a0e2489e425b80c60e4412d89330ee243e212dc063092e1bf412ac6150c4d018e0318113977624ca031c1131262021c00e87710092096c49a8757123608d41c6806307ca0aea089c8f3010e1b3430381130c4224b412a893304fa01243b2874f123624d411a83ff07ba396c488427d8e8e1daca58893504fa21f43eb892e84ab125c9444113822601245dd874f126624d4357941f11f5044e089891b0eea1f12089c8f30c0e507c08989330ed624d411ccaa309361b249fb94ed17aa18e449741338da21a7413b8926822710343a386cd0dfa29344a1877b110e1e3c3af89170dee04cc48883bd04aa2402043c1130092021c45d88ab04721d9445c825b8d4e23ec1a894948473044c024808711561d5c45e4113822622ec3a387710ed608e412d83db06f20ccc19086b307ea0ff445e83ef07da10741d5843f95460d64a5543fd8b96115422785f30b9218021f6c80b22de203c440823907de0f6c1bc825b0e8e1b4433586390e590cce08988bb0ed622f411c8333114e08e41f783db06f2096c3a385fb07fa27821edc11311761dc445c425b822622ec3b8825b11710d8e19086b30d2d096e1f683db116e0d8c12d8239022622ec3b588bd114e22841f7869f07fb0ee4451425b86c608e43a3860d114e22d445183b904b50fd6199823886c7044c45d876b04721b24359845508a60c8434b86f306c61b943a3845107ea21f48b788bd21da1cb473088a487eb22ec36486b308aa114c19086970e1208e41bc8747089e1b4434e911f115d0f6e08988bb0ed60f6a1f6c11311761dac2f983db84fa22da1c0c3b911f90df6a0f8aa286c70fbc1f68918864f241c484890311d224141bc83da83f307e449087631245044e193811311650d1e4928ba6864f507c193433385fa228a193c08700924cd455188ba86071154229871709fa1a5a11cc0871155044e0438767115503ee008801b11b603fc4db408787ea044c45d801d0022005c00d88af0bda07fc2f8830301f6451c1c083331136037c45e8087064e10fc45c8775292e0d1c2858cd11161021e1fa88bb06060e0419988bd228e17c408988af01f617b41be889d092e0044043849f08a6126c228836307fa34042c18239113e147c2a086d511610c0e2f888bb022622bc35883f50022007400b801b15821504a4b83030c320d4c47f4303803a006c00880171176044c45786b10bda2b042a09497114e07fc3a3876d117a0d1c2ff83028c3317c445d8113115e1ac41fa8049087e0d441c688fb11721d4445e45f1957a22ea2f6c8bb022622bc358837d113a0fd424b8011010e00744a0845508a6110c27e85e90d2e0d4464d45e986b20d9421e43f5892e00441be8087022622ec24f8455003a114c00b849b00360fd43b68775087610c4a0f88af292e22f444e86b1068e13f434b86c927ee1a542f644fd893e006c379870902f2478a1fac8bb283e13f435888fb07e915be3aa874f127909de227845304ed13f608988ae86fb22ec089844f08a622bc358854709f90c0e45d804928b21dcc45c42f98e9e1d8c49f427d88aa114413e85e8822722ec22a801d0022114c00b801b06fa01242f886c70dde044ca4b941f0ec61a5c35388b8822722ec2f8856f113e4474458811307fe0df43f085550dde1b1c181828308aa114ca0f86970d5e1a9c17c8f7d117117c61be83f5809222ec45e874f295222e21bec30311760074008801700361db43ba8773117a525c45c860706fa1a741a383f50dda22944548323154622f400e801b0022005ca4b8347093e126c34a93f708aa114486485ed8d6e2f321a3c8f716a90c0e45d801d0022005c00d88a10bda2ef42f888bd116e1adc30c87470eea1dcca4b88b90d3a17ec367887d10be45bc18188b5115a185c5e98bd515450c0e2f888b71176) (q (ReplayFast.packedGroup 6 0x3d521b9cf6928ce3cda1b7cd9f02be36821b4d25b1e7a0bfc1b7836886a7004401a882f10664b341998797093a132c8f986ef00ae0a0c1a941f995ea07e46ca436f895a18ac2d8941f1e622c1422e81f91b3626cc77d8f5a86d30bfc79e84ad26ea0d8e31585b11eae3664420881506b711747974353861a1db44af4347905e20cc410879713690ce69ba82fe866700d48728821283a41d4a6d43278bea536a191c58511090c8639a8a2481534ce4054431f80a220c44178817104211748fa94da863b16c477d845c85ff3c6417f8f510cc6199418e85c31ea90c769458f5885ff3c2479e82ff1ea10c0e79985871e710bfe87e87931042536c2e58797106643943ca88170962198c32e84d30cca0be417ec9b91e710be6008845d08b616c499d928b1eda368c26787cd0c910a5e4dc8fea84eb199432e827519ee3db444287b50e2109de32e8f5684eb197479b42718cc63ea212dcf5f02be3d7212ac45d1082205211cc65d1e3108c600884cf095209c4954422f867a0af431a41fb8e0e4a320fcc0af008d06de0308f3c82f7132ca3c4179816244120b9c31d063e1e0a09cc2750c1a21ca09ac011130d04ce63d80011bad046e74286551d0d044e3dc8bae82071ed404040ff8d6a477a07ecedf1cf237bc84092d31a6903ee2a1854107d503b62aa81cb1439021e00893630fce1fda031c01128d5017678d81811d7100463e28011036e1c64227941f16da2a8a024c65d1f89006e258824d22ea11b200bc37f04120fda008c7c50236005c008801b068e012200dc011002e04ca008c01107be021c114941f00c6110c2f48aa280230044a0f82fe8023004400b811b010e127c24d81f904b6012438c871b283e2a8c365869527ee17a4301830716b6234447388df11ba18f42ad8bcc80230174043844f08a2190400b805d089e0044229801b01da2be4358835b01f61b1428180fd04721c2497d40fb810e03b400b8af906c602c405e86b109ce046c22880fb04b6012438491c516822ddc546869b156503ee2278453029e140a076c05d010e113c2288333002e046c07d805d010e127c227849b003611442428cfb16663344058857914a224dc46f88c901da03a40ba8e791ce62bdc6b740fb802e046c043849f093603ec383871b01fe07e4110857f283e2a8c36586c927ee09546a58bcd11ce18e447140ffa83e0dd207dc087093e006c53c817902ea1bcc110837503f103b667d88c0803b33ac69e80b31a55005e00b944900ba046c00b801d01da006c1ad801104ee03fc8a38497011a1acc24f82970092040c19c8359070608e4379870902f203ec4db88e7119e0be447288d5075e1d4a081c0170036007402e835b002209dc07f9147023603b414b8049092e02341908087093e115422983d70e3a1c5c0bc86cb0d9207ec2d88103044605cc19382fd1681040e302930b151d03b600b801b003a01741ad801104ee03fc8a38497011a1acc08d80ed00924aec14b40ed80360d6c008827701fe451c359832108aa114c2288771124603b448f86cb0a361c5c1ab833881db230c08688d70e8e021c008849b003603fc48e869d01d228f426a8a590d7a21f40ff8051226e0c0c06380bf0a1a4fdc0308acc803b08bc00b83e1064210fa00bc0170a8a021c115805d06b6127c008849b00362ccc2d0859b02061c6c0dd801d02f646d41918aa2803b005c1548545010e08ac2d08775003601741ad80111666040c38d81c1010e08ac2cd858508a206ec0f582311b92402c41a9000802f01741ad844f0022006c2288373003a03f400b86f309fe236c46988d7117e1a941b4836f187203ac3fa878d14f6014409a81391196147446e4017803a044c24b8011003603f400b80490e161c2404689b6802f0de402e801b002203f400e86f30cfe1a44342837302360df43a3844f09fe03b424b84550022005c24d8451052e196468d860f090a1b84324835706a6396494792a70b410df611883e320150de6227805d0036004407e84ff01da00741b9811b06f20df402480ed09360a5c32d8d1b1cfa183c324437d8e1239ea1bcc01d0cca1c1c024401da83e0dcc08d837516e21c6c089801d079507ee043844f08a2120c24280670c3505ce043844f08a202f42424113893e29e400d81790de60dd404381750446125c22a801d0022114c228808d06fa0de408991c50e2e1ac43578715020a0ad49008891060a43240b988e10c363ea2089c087093e006c0ba822306fa0de424b8011011a29e40bc86f306ea100c02e86c906d6044c05f81fb00ce16442fe8091151d044e043849f003605d400e811286f3125c008808d093e006c0ba8087003a0de21bec49f14f2006c0bc86f306ea0dcc08d8b7086f3044c06143758d8a1a9c8e24373810e127c00e801b046a1dd41b9817907a60ad4183844286e7021c11a877506e61c942d04373803a0cc2118c231122a0e04486436987760eb446a411b892e507c08d862a86c729ec02e435b810e113c228833380ca121217fc6c50d4e115422986970de6184a0d0c1a1232d0be646682ff11ad09f616492f684b715bc17c894683f307e43bf804884ab095449f893b11e1095612a88ef0ab623b212ac55f0ac624e211cc45508a60d8a117c0870456529a08bc11700e1046e35788fa8227027415a405d80ba24ac089891b0ece012408d877d0267) (ReplayFast.packedGroup 6 0x8c42d28d9284eb09d47df8e271e3e06448bb86590b0a22147f542fd9e021ed48bc82fd06463c2a118c01109523a84118834b0d02176ca0585ae80cb3cbc1d7806507963c241eb83dd95060f6e939881f0f4e2d5c4ad43d785fe03841b4cc3f058612c4a0f8b5722f24fec3d085851032221422e927310ea288c1b4835b18910f2e1d7806505fe03845f18001063a32e21e2c0110fcd0c7600884a9078a33dc3f3862b063a33ca1e2c4a90c5a1c6441f43af9e5e01941d783b987723c2a1ddc5b505864b7a1dcc3b900022a0c32a85b524e64c2c40f88571ebe1e9c77d89b316ae403a1dcc0e118890ec633a8d8e875f0bfc67742f9a7f612c48bc80810f42206422e8a230b0a22143ce882121ca507c32e82750cca3dac6d182f90bb62d4217ecf010cca3c4a032c06505fe0bf41d883af07721f8c67743af9e02338c78287b50fc5019617f8f0b01c23c941dc806519de3cbc04087a1103212c48bc93fb08ba288c6cc40659e4a310c79883b91e3233bc32e93fb25c2139c2d88629077601941d743bb948e00fc011941f01aa3d5c10882e523ca0adc8ff816926a101960de83bb00ca53e21ddd1e3037a26f21dcc2c3057a339217ecf150cca0bf21d8cfbf0cca2f5a1d7d1e323f50e3616388088703215494c42ff867200849be806780ce02e419c406780ce3c6213bc6590c5a1c647f5406780ce0bfc062802114320bfc0628067070209dc01080110fce1e1c5d59267067a3c9478482bd03ea38bc6c3832b13b50e0679e82ff00ce0e041c680c500420ebc00887e71e663c8478282bd13722eac2218f391d3207d420b81cf13b90ebe00887e7095626e4332862b063a3d9a1c6c2ff00ce19944dc8da2870312ac32e86650c5a1c647b640679e36019c09286651ec1019e78c838105fe031413b838d25f200847938f5d1106499c7188f0b067a0af4147832b141e019c4f4438d871a3cfc00884ad21fe3cc47ad83ad9df625921c6c2ff1b310e0617f80c507020e3478d4391912a20ba1c6d2f907110e0678d82ff07023cf21c4c6631ea90e0e297915087033cc46cd8f27095a3c2c15e862d0c560cc42d8824326f6117417a916485d7101c8ad82ea86fb1a4c15c42ffa6ea0bfa1bccadb06890dbe00884a71d4207e4294852b26ba434a08cc01128f6133c8e0803f00424a5417387e703ee0d5c1b5811903f21f520b5c011252a12b4750816b24090bfe1b7825b05fd0dbe17f80e1283e02ac61e8a5706de07e43318c4886df03840558c4485ff1afc07082fe868f1edc3ec924a85e70bcc1e2433981c2310a17fcc3d0cba312a12dc2e5173e0ad20fcc011095a3a8426787e704620d2c2ed899525163d3432441b7a1ae3bb2083c6c9275d011e26780af27ee011a070c347020e07e47848f3d096206dc677825b27b60bfc070854d010245e43ce90e510424b349b793d9099615747b140e1858626e40708f2885ff367c6c982c31e45096e12d836f02be2b443cf8b5727b63ca20dbc347020e07e478482ff1e7a06dc1bc833904b73da412d8f2286f333d467b930f243e1e4c2e591d486eb208c2ab8826868f17cc08382ff283e0d1c1ad83750122496c797437583f233ba1adc4cf243e4fdc2ed8230868f041c0fc8f0905fe3cf41a3835b1eae0dd4040879d108236621bacf570be60d6c0488051017e0b0c1ba83790b8610da1bac5f324b60da21adc051017e32e467b89c906f216c42e1845d19d10d1e17f81b71ead096e16193db1e55041e0fc81071e120bfc79e84b100a2096c1ad80bf19e20dd47ae930f05261e4c2228a17068e197c410833309962bbc26993d90c8e1574188876d1ecd0dd66cf837d1f7a129442b865f293a368a1adc25b05fe0ce690f85ad2401041e92d82ff03f23cf419c85f300a20d6c05f836913920e0401a862910ca4b34083879300ae0a0c18783152952461a1adc03505be133c90f864f27ee172c2f094db1046209c3cf88170f36015c02a8283024e0c341ba835b0c510dd61ff84cf05be507c3b686ef0e061d04054842d06ea224403f8cf086eb1bbc930944124010ce62f981f91e120bfc79e8051067202fc1b4837513920de41c0c5b108ba3cc21bcc0350c5221043c9805705060c3c18a82c7177a50743d687fd29b618e44bf825713390dd667b80911e6d0da665c80911b290ce617f81b71ebd07e61b481f9067212ac014919700a20dce31685470912144a19cc1f90b4e0da20fcc36903f200442558f0905fe3cf419c83730c5a18ac3f389b90e1a16c41ba8f350cbe3ce21b9c3730cb2057c4208f351ed6205438c8b1886730bfc25583390c5a18ac38f85c906c716ac90043399e123cf419c836e83f307e41b44353906220bc41988170f2e117422d805704a220b2181c187109907e600882ff09563cf4258941f06c618b431587e713721abc38685b10b762d440fc84d306a60c0c1bac45d0e9a20541418333259a191c4af830c86a736742c38da283f318ac2d8862d283e20c41a9881708ba07e21b1c4ab1e7a0ce41b1435b8b620d6a1b4c3691e120bfc79e8379094e056c1ba862b0c5a12c4a0f8f5d160a366c987829315b60d4c3c98a171eb63054269437f8aba4f621bac3751ead0de61b48f0905fe12b412d862d0c561abc2e485a9243e0de21becd9f0a1236521bccf5d1e62519c6cd425b9e12096c79e437582be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37f4a5d8831102e116c27393b90aa21c642cf450da83e14322a6d41f03f207d46fe858929762b4c41885b1102e1534945859f0936110c6c389e48b6718c4097858903f237f22bfd41f1f5207e46d64579817248122b1d1d70f91155e7268eb117923f2228fcddb17923602286c4ab078a011c9a9862b12f2302227ec4ab283e0f1427e8021143204647068dc11aea373ca5d82bd082a0cac0c688310f96200c40b9365079a116c6c586fd09ce2e6a08cc0ab023113f66108c0b195e0f94a5d852d106230d43e5936484df12ac1d8420ba83e03140fcc21103f1071e6eb80611f8901260a3826f038e082c286804926a631ec2d38ca08093012427f92f909f9143603287870a1a169c58b8e85091a3bba286c03b1cd2114498444ff811e359a105d0a70b4e40fa0e3c14704de071c10582550b6209dc9a9928b160509de32e84ab04ed082e03281471f5600ec6e3820b0e3212ac8518a9710c2139c0d1845b1de231cc40a420b80ca006c2c690aa838f09bc032803b1b8e071c28684ff04aa09342d888410c520c6c3c988010dfa082c185450d8af2150c94585b10a19071e7d5801b0b1a143411990aa803700ec6e38835049a006c0e38831105e205c872882108b61174874942b0b6609b436988450ba90e763db87c884df12ac032857f259e155c13784ab073a169c28f8ca0873b375c35f8c7a84df01443c384ab00ca158c014858124b2499c2d38a190b7e0cf424490111bfe3a14854826f06560a842c6839d1461158e8208dd70cca4dd47e2455780ca155c2b182a11c061964700457f89563ea4967857f0b4e3e2a2bfc5790afd16be2c490a28b573a1c0308d6e8937126c7f584191f7d16866eb8591a5f237fa2c1cca300c230122bfc4ab1b5a022462b45799f5a16342a145638ac616342c48e110d7e32ca2b1c24d1062157e40b89648aaf1e1c2b1855726ea157c12684ff0adf25745694563806a155415084ff049a16346bc92d90b6230422afc58d0b1238422abc5570abe163432e8fea8abf0934419879721fa156e32c8fea8aaf04bc208c58d0b1242ea097c035096204bc00d824d025a20c4417883309fe205c410879715a6116c9ec80570b6e10422a6c7251631151e2c685891f6d150e01a84b1049a006c0978831105e04b440b882108b6117423586a1105515069b790e903820b1ca40451f811237fa28ec29f1559146e26583af08a5144e0968a748a1b4e2410380f68a17116c22e90fd18821e4a281d3531a8911b696684cb1a850d0692d8d2084af20cc3cb8035257e0d020a3c14704ae0e369a98d40868320c4417881710421174338846c84af051c6a08257213612b4316862b0d5e16c4a0f925b0b7609644c9838d2071095e84d825724b640e212bc06508ae3e949ba84851bf6327401d909d10821e4c40a930927ea117474082830b62095c72383410c41096626583b908a5011e25680af008e2df2105d3f529ba096412b820b04120f3227fc035096220c44178833102e20843cb845b08ba4f64a6e93090b6e52b2228c8410f25113e0e0811487ab13fc690414787aa051c6a0844f2136019492d845087ab051c1ea44ffa5f2351227ec65d1fcd135635f8db4892f197481f444fa072101697c909a87ab113c92d8444828f125c6a0909b095a507c0a3862d0c561c8438785b10b76114c4c9838d87aa09320a3c0651fc63e940a391d31bf600ec6e3909916be199484f41479fc601948068415057a115c2428405193a43f4146831f0f3209343f78bd1071a0c02094c12906da051c8bd44a19a8e1974687449f8cba3eaa18fc8330f2e115c01a92bf063d126e20a91ec892f3f8c23ac65d213910162d084432362093451c8833082a1e5c202445585ca0ad21fac4cf07e9114e26593f7220e0d2a228cc7d1f8e3e3487e87990f261fbc41094db0b9611447fd81250cca4122228c28d082a0af41808665058e41243268809099e410c5398dd8889f42cc32e8fee888b3f1c21fc65d208d10de062937c883b32ac32e8c64822304443c144079f6619747bb44059f7e43f463843fd98b2391409694dc8713132c1d740659e7a0ce41c483fd00ca0bfe16a82b5056e26e42d680870c950196032838905fe0ce41fe8cef094a3c2416a82b50c560adc31682430b5a16c4325864d080a132c3fb873f0eda0c3414190dd05863c9a201c9b919f10ffe387862c87fb3d5432a8f5687ef132c04092cd0f390c8e933832287133c641c4833986724be403243f582724562008c01108e90fbe008925087db00444334273802209ca1f2c0111d410f8e0088b608543004415043e180222c1a1eec01126790f5e008946c879700448d243b980221bc21d8c01127810ebe00891cc8737004487f4369802246321a5c0110941007e008801e85c70e6c17182b686470044a4e84cf1d420b948e182b7056a0e8412585ad0d2e19442978062863b004401f84cf1d420b948f2925305760bf62d6864c859b1c9417c4065859a019217ccaab106209342c2862484eb2c5498540e18caa0242032cf2f04ea019417f80e105f20ee417e83dd06d10bf661d8f031c4a00040c883b085f32f8c0008cb9063a33c213acf2f00ca12c417f8cef05fa3d4425484b1283e0f6c13a832305862d5c2d287a1103211742d886270e1a1c7c17c8aed1e3a08c46c84323a83e3efc5798f290f6a) (ReplayFast.packedGroup 6 0xff4193935b0aae0f147e643fd98be313c32a85b518d62b4c1e28c6686f3393460b85091c750c861a381ff06410d1e234822f00c90c86234807d00350bf6312822f80d6051e0d7807b8956465c00793db113101ae035807b028e08bc01393551d7211a40328e5502fe033403e801b0c7236f454281c307021eac3d68fed0f961ff45df948d0a42304c7f84147845e01f4234807b0036507c032806b094e051c75c815b1b1218543154147845e01f4234807b0036507c032806b0052129c01382fd028e056c04681bb064201f4234801b293a197c656414798ca2d145e4814726b63fb427383791fe10c865e48147091a4d6c70284e715720de470442fd983e391472a930f02b6157c3c9422f80f6189205bc2fd08a901ee03580b700d649040358029004e01ec3238ec31d72387c014925b1d56499c1568295045d01eea0f807b0641096e265837d069501ee066806b0052129c323937d232e02b4114817d00f636f46d78c0704b6372a03dc02724b60a540149267067a465c0be80cd00f6129c1c083471eee31647d78b2b1f520ff49118fb2868f0d1c9fa8b0b03661e4a1fec4cb06962b6c2fa9400868f31946388ca7057a0cac5068417195a2d7c20e432180d600a425380271caa307c323937d232e397c7229267015a05f487e8d710cba1e4c44a83211d1e3a2c2d8860684b70a3487e82bd068d01ae1fe80271cd63b3c234806b00ca01f400d825b18fa4d4c30144458cbe412212dc035179212349ad9309208637648238793099a2084a6d865f0b964954824406ba52e0ff463e84ad0bda0ff4767807b004e39ac0668f8d1f8e01ac87e82430f260ad487282c721d23764056825b088919c656d862a8cd70af4195924a8c8f06b48cb434786560d1c3ca40b7816e1412321d25b1f5118e625380888c4b01f423486248be3009c72943d987b218ba2afd0e5150a35c21fec07d08d2157c00d941f00ca009c1fe85f10c7219541939353004e18e43238642864f00d4984812d0f26508441083268c8f011c65546439b5e301c2da8c4c8c7335c432a80471d1d17c61fe807d08d2157c00d85f3004e198c32f84ad1b7a3fac09281bb1ac617c21fec07d08d2157c00d80650c860ff4755946726a630c21fec027150a1eac3d688170f2e49cc9a983fc8abf157c25685ed81761fa42f645f7801e22622afceeb0c7217dc2af8daf015a096c203455f895a157c6de80ad13ae17b22afc55f21f9190e27186008bef190c3238965102a254c42085f68c8f03341c08efb039e116c074943a8c87009c74046418f56208c4d8438180760e0231ed353183d18e694b8c9c8c4b198c00d46218076371c32a8f79078a3dea013c787004d186e1e28fe48c271c648038afe8abf157c3ca460d895a17b65cf88988bd319746dd4321a1fa0a3415e879316d206ce872824311e9066e93c8254804f0c84013860d033602e400085051bb1066e30693750c1a06cc0cd80270bd2301c4418daf261e057c3c98e091042536c2e5861883670c84013860d26ea37620cdc1b30b01019e35f8dba804f17a419085ed004e11a42568e470c1a465c9be935310d6066c03384b108d2184c30d92208c2b30c4755815f0c29186ea0f803b0caa185454287ad0f2e1ff42a985cb0c3232ac8878fb28c330b5477690d70c9518566188ef51d562b8456d829314e63bca309cc7d1d9e3e34307c1c30526285a306c6050bd1181e2fa862e8c0b198c7f146038cc63f1a2ffc027034f465c0d384368bd3009c03e84690bd1138e9398efb0bfd0c86190860300fa11a425684e30036391c9a985ed0cc619547f8831d1b79180e03e8469064212b4271801b00ca4d4c01d8dc70bfe18063318f768bff195433192730bef3fb44d98ff08a17254c28543218bda009c03e84b108d212b472385f715d2019400d85f126fa02bc6038ae50caa197ca5d8e091c16381431584cb064117c603e84690036115c24385f10cc619542fec9f51fe117ee3318c648bef391c256846900fa00ec57480650036220c6e386550bee32ac77a8769150917de316862b0b621abc2fa8ca71de6070c9c445f596be0e2439345f1818a0ab414a89768bdb009c03e84690be617a6573801a828f00d409681472611175632e866520a5051e8eb931c803701940a380490682006ca0f85e91a8a12c466183c51a42350c2ea93a9039646040968cce8bd312846a2401b9a8a006c2c485e1878a350a00dd41f1a0618c400d8cc30943133c9fb82308683012425083411a89176e14d83688943128402481471a8e260412a41a58a5a0692250c0490942330a2eac3d517dd12860248d4700c212822d9c52d06d115360008d0e8a1b19746a341a5834a4f72024c14704de012227ec12d1add09be13784fd00ca14342a680290076019492d8a19214240442c494f30f5a1e5c2d98ca126a63f9c5f2818d0f0e3a122d9c051261215fe244918f1d09153601d903b0b12072ca7987ad0f5e1e5c3e9857f18f600849a98a191f8a3fe489d818d0a9915fe984854d8f0e39a2286c4fd283e14342a68dff176a011c08c836e8a9b169c286d41f1bae07e481e44fd80ca13f4137850d0076371c318801b0b1a26e4852450d8076371c7d344fd8c6201942bf826f0a1a15343e386310a1a15343c384fc8a9b04bc2c490a08a1b12aca0f85b30a1a07e42a681a30a5a)) (q (ReplayFast.packedGroup 6 0x5ac00d809300b212ac2bc8065004e19546518655064e519c724400d8446024c02c84ab001a0686057808a801b05d4013805901260684111846902d6019403e801b095615e4024800d18020e041ce417580b2024c7a08048801b14b4255857904de0bf43d6936f038205d4006808c85fb1e5c3fe948d1cda19cc640426f895608be787808c844701640d1804882d7024c90d8058812701640248093044605ac02c8049004e01f423481a1045e123c0328341083a0ff4193935b1f9908be02c8049044611a41174093963e024c0b58dba844705ac0498059009214b425583e51b7505ae0b5804900fa11a4111805908d2123c17e42238cc60d020b5c059009211a4111848f02d5088e04980590092068c296866300b201f4234801b16261994701416b8cc609ba049c0590092068c5e5816b00b201240d1808f004e01f4234832101260194062801b04f217cc20e8fbf090e06344ac409386420164024852d095605ac01d81a3096248448cc91330382088c049854b0f56139c40b845b1f890c8627f8058845f068c255822f05fb068c29683ed23322b14268416b80b201240d18bcb0342012402c803b0962023c0d184ab02d608be062808a8343012458b805882d7068c2968b13240e12ac90891992266070411180930a964b643d587ad09ce16c440b879708b219946418bb91f1d056e285939e815702ec3f4806781764c0c9be84ad032a17da02cc0ab26a602ac0338fa500b201249ba802708d235c4603930f05261e5425687b70fb2205c31585b102b649cc6ec415b93aa49042c08dcb00ca05f4195832129cd02ae0338059009204640ad80ab02d6068432a8ff08343198c033415b82b611a4024805900ce04642478065004e198c7e38e55064e31920adc05900ce046435f802900ce17ec0248fa500ce016408c815f0342198c2fe41198cc636f2033c04900fa11a400d81952606012403e84690036123c02c8067165a301a033c059009201f4234801b091e36f47d290fd0f2a205c03389651bb103d632a8c0c81df198c6dd406780fa11a4077801a80b30124013807d08d2019c032801b00b212b407a815b26a604641b78655208e0c9c655415b880e138c7e39103208d03d603e846900ce006c02c8065095a00ec024802701ea056c1cd93531b8e410c7458327194d056e271860281eb01240ad8faf095a0e6a02cc07d08d2019c00d80650092009c014822f05fa0d1c4ea9353232e05f41b780590caa32aa02cc03b26b619cc096829320361e5419587b70fb2016407a800509ce2c24130436f9d1e057c31e434788d2019c03e801b05fa19543318ff085fb08bc01484a700fa11a4033801b00ca00ec024802705fa0d1c4ea839b26a6465c3158e8b201e329c0be85b1065619cc09682930f2a01643ec8320868f129c03e846900360e6c3318fec85fb11a4033849300c908be253807d08d2019c00d80650092009c722815b1f5e0e6c7d9910326b63ddc9a98c5882b7009c722807d08d2019c00d8065007653cc33187ad1eee1e5c9a9930918b1046601d8dc70caa3ebc1cd8fb280d7198c7f44067809206549818049032a16040358049032a019c7e3406b8cba01ac08c8049032a465c00782b5058e43a43d68797172a3eca08cc049032a16040358049032a04648cb800f056a0b1c87487ad0f2e2e540338f8c82330124256839b1fda0eb47e3406b809201ac077c029032a465a035c4ad009206545878c7d00cf465c212800f0b620ad422e82c722c90126234822f00ca046401a805100ce01ac013807d009217cc0ad82fd261204b4193935b0f2a3b4c75787b70fb200a48698293143216c4763832b01de0c86002826085fb38640af8e2282b708bc234807d009217cc0ad832100d504660ad81190b9e01aa08cc06b05fa019c08c846900fa01242f9815b0642195461b4321a4024f6c2d6861882b70bf40338eb68233481c0d79303184d019e035832100ce04642c0846926a617cc255837282330464033935306420d1ca0f806b02b60dbc9ba935302b60de41938381a6b6377a1bcd35302b630121b7d35300d612ac02383c50c5616c41b783270a3d0dbe6008ad31811056e0bf80cd150a12341c087ad0ffa523432f815b06f232020adc3c5137232ca08cc06706420d1c03580270232056c1b789b90cbe35e21b7d3530956009c54287ad0f2e197c9678c25261e392a08cc06706420d1ca0f806b004e04641b79375073b19546bb436f8956011c1e2862b1ad225e46b941198642019c9a9834700d6009c54287ad0f2e1ff4a4685530b9604644da8c2282334f6c30c4067823200a419085f3068e0bf40358a191f7e060c26a836f00ce03342348a8507021eb43fe85530c3625121b7c4d505fa0464014806b14323efc1a383210be6507c013846921a6171c19e8d6706de142401a930926b61e541ce8f7a8a1317cc2349485189e31ac19585cd091228ca1b7c3c506de297c5e48b4689ab0bf42f84379950a1eac3d688170ffa2f6208cc34705fa0de4010806b14323efc0c18321004e1074066811909aa2a141c087ad1f921ff41e2948d1f99046617e806b06420d1ca0f850902321afc32a8dc2823307fc08c83c51b4a36fc2da8ad28a132a143108a210f5510767268e3b0caa16d472c8ad308390de61a38379064110761e28e5686f3009c17e837900d6) (ReplayFast.packedGroup 6 0x80498b94f3023609bc97c85c314e2327c98c8c2e8237496c81f8ecd0cb214b409a90408137507c2348065013612846eb85a12752301496d8d6e813711a403282ed01364ea497c858325b616aa04dc1c7207d024e049809b0586099a04dc0930136042e258917901021e74410942b21ca4dbc2ae879f15a2429c1fb90a0813702043ce8821096245e42c2809b0126009c23487c700a251949ec85cb0a0e2ed46ff84890752487c8cd918f1dde046c60d90a08193385432c8e12813740f4049d25b004e024c17680c901360b0c9ed830a8193032407ac4b122f202043ce90e526de2084a15855d108240ec1fb903e81930b0c1748ad51311026e01d8077089602048f891450f3a2104148828721ca20840b990e926de154c1f9810b0d821faa049d25b004e507c049835b016a00042588469013600d424280f505420324269898f105e20cc410879728ca015c2e582830c3a187c3bb83148193032482040f588761c642cb928b274a44643c040c98cb2161c826409ba83e0d6c05a8001190229942428659190610ec57f87190b2e1b644c581ab0362264419e8c6d077a260a049d25b1bad009e013816b004e3dd404980270136009c7f38093004e3f8c17c87191fd619646dd81971fd1026e2d282c31f7e0b347f140278192026c01340c9813600346a280930136197433280f508d2006c00680c917de12c40ad90fc8193032402c4231899e1e4c41092748193507c00684690462332454a8bf51aba2bfc87e80c9063e05f40d581990f2a141c1268cd519be1f2c8cd80cd1aaa157499740f58cca197404984690136006c00680f51ab2356c9748cc716be354c77d845d0b624a2c6a640f580b2199407a800d04460a244bd845c851312a4332941f001a205477d89b321ca4b345488d5721d2127457f919505e20bd41c381ab0b62403c1a48cd28463065c66140f581b602c401f800d233a351a04dc09304620b9c04d82a70b49026e33280930cba026c11882e705120b047d484691b5e3ecc07a84cf05ca0fd417882fb0c9a182c4f742898512315a173c09b04624a7464e42318136024c17382310b4a199417882fb21d21eac3d688170f2e117487d85b125163172118c2e71f52197404982310582199417c872514c508c6258941f22f2161433288851f722cd41188db285cf026c32e84b10126507c94e82bf22f216942c28665110a32dc65a8a7d0462303a153c2c10cca0bc487487ab102e11742d880f59f6a51747c1409b8126197404d8fa508d24bfc15f879f0b4a20c433280f5054e0194a5d90b31c0e42d442490ac854f169485992e91c0d03d625882bf0b4a45e433292e1283e03d44c984751bf6212484f40f58b6216942589179213a03d452892ed1c0503d625891790b0a37ec01f80b1099e216417380a527ee26bc15386db08724a9204dc65d0126026c7d482f90e4a1c643328fb91452065c2d28db28137197415f866508d2024c2d284a9096245e42c2888505f21c9404d90ab032e380a04dd0bd063a3852049c0f501363fa404980f505e63f9c190c5c30cb24a2c7f542f39f8a03d632e80f5013640fa07ac65d01ea0bcc04d90a725f24a7465142fd834a0612179c09b093d0aee0d28f80844700346a340f581360034286409b81363f1492d8fe6813703d404d82230576065c81e42bb813603d481c82238c86088c17983e909460aec5da83e50a5614a49ae942f0a7a189a15dc3e9004a120410882ba85e74a740cb8ca08577128c267846308ca13d42de8b268447190c94e84051939026e04d8dd701ea026c6d6929d0b22301207ac09b001a34840068d0f001a03d46a24197a83e128207ac0db001a03d43328d4881eb133ca0f84a50b86189c96393f710b22d4c389871b05ca504c34b84dd0a6a119c8f0800f0575036e0068cc2819312c487e925d27b1026e049809b01b640f47d48fe7094603241d890a081934bfc3ce90e526de0704258803b012a0b1c3d087b90f4a201c3ee82bf253a128c23494f3253232840328eef004a065c296819918a20acc90190111d0a0e54064819106560bcc33540db813600346a2409b8126026c07a92f91f8a11a411180db00ca09be81d84a907364c5c76640db896209bc7c592ff01b61e72137d03b044700ec2348f8b25fe0afc3ce90e526de53cc94c81c100ca3b340cb852d0332150491b8ff916260e5473481910656293c82040f581ea026a06dc4cb00764394410809526de0b1c0e0864d08de482a04dc09b24b63f1204dc09b0126036c7c5929d18f5036ea0f84a304464a7497f879d21ca1744386871f2826146c64f936f038200ec23494f3253229c40328c2f0d2e036c90142238cca3a7c7d6409b801a343c0068d2108d2006c0068093004e088c2e1928b0135088e006808f018200ec258828d21fa285c3c981c121ca208404a93d9058e141c90585c30ba20ccc945870d0fc2257c72089708127426c04992f9207105d612182ba82d7003468740f5801a4be469040938126327204dc66517ed024e02c80931f8e496c7f74093a53a190c7c64059801a3502024c00d17dd009e681800d81260164255807d08d2088c2bc816b003605d4137800d011602bc07a400d84de05d4006846900fa088c0b5801b009201940498059004e12c4193865515ca0e74a5d80af0136537c749426f82ea0034234807d0446))) (q (q (ReplayFast.packedGroup 6 0x7a100c00d1bdd075e2da82932705074e9af834a83a3074c80541b38366074464b41d3893619ec78b41d1836631841478c54838f003469a41b39a463f7c1498f728337348c3ad418b9b56031415e8647201505ce25489b9099e281c1f2416f8caa197c65b415f847a09040b7831082b331943318ca8825f062c7474121831e406a088c663214d04260c29176819712a4a8140498e8e167a00dc4eb09d2032c43b400d801a0124681812f00360424987879302220124006846d024104be00d8109261e1e4c08884b10f2e20cc09784d282230444090801b02124c3c2588793104251942e58049001a487c6614121803604240af8120823308440ac831c821301240068bef0092006c006811902e604246a18b5f0cbe3522084c173023200ec00d85f308d2371c032810902210466024801b001a04643318d0e82e701240b9801a8223006c331811082e700340b5c6551a8d0566252832282672b4c66241218092088a08cc001198504460b580498036198ca0f84690be619540248f751f4a3eac06dc4a905aa18ac15a862d13721abc2d6824b01c502de0eb91bc8093006c024829309624c3c3c9882128ca172c3cb883309a6197c7de817d1e460b0c23485f300a2122432a8663001a02dc258882128ca172c87280db040204bc50b90e90b1e0fcc86587ed10a5036e08880db243e37ea088c133213902de2f982ad1f7e3fac4fd89770072031c21983eb0e4a3f8a05ad49d14a1012600d941f0be611a402484a5023204840b98159016e009405a82c30c56499c2df862d201a5274088920082e7195484e41598d0e37ea090c1190c0a006a08cc01b023204849ed866317b60b0c05a41218cbe26e40904133937242aa090ce030002329208cc01b01eb198c02cc65f052d015632a8fe88093006c2f984b10caa197c024811901ea49cc40f88190f4e20cc5ab808109a6036c02a8121132601640008adf19490486090813280ab205477d89b3259a0154858413388d2024c05e8c0481eb40e407a80db8586036a08cc655096240fc939881f10321e9c4198b5709a6161484e85f3059a221419a4049803619543318fc524e6207c3d38b571f7e0b340244055a01e1254a4e404980aa012207ac0f5026504462d680e2821f171c2df8b22821302f404940e385aa3bb412c8ef881b726e49ed9014816f507c2f9846914ee0b5405a84a5056a18b431582c30b5a2b6c638864b14c21cfa05ac03b096202043ce81b304bd024e16a92011dda0c442d684270876444c32584cb0dee1d0202cc46900ca376470485b52616060442b94f71b1101562718fc68093006c33185f308d2012402c805518d62ff426782e5016d016600d866305863efc7f88fc71b7a0b942da946f00ba4c2a02ac6631fe24ba408c40498cc602043d0881924e63f1a01ac5c50aa1009e22387228037016400680551a0601540068d41004e0154234801b0092036c0498035001a044201ac457006a01440ff800d0962112c23480b500f2095422885b129ba015c1418291050e0944242861d0b962104a3288151046209c22d80090f621e2c08480e321d24dbc5458158816b18c422b8051283e00342588469090a330c12b80b503c6290c266824716ba093416d85850afa26bc861843515360e4c11f40db801a0154234801b03fe012406d80931a8601e401a84b108963bec22e810f21ca20840b9812f21d24dbca3293d9049a074c0e886c104da158441888330ff21e5c31f80570d860a441a7410f9df6117422d86a100f200d42258793105e537402b824d0522094432080090212038c26b810e825f4394410837f26dd036e23480550036009c04d80da8127015492d800d1a41016600680551a890126049805500b2012208dd10d0661016602a802700b200346a0800d0002330c254819b02230f146a340b385aa4a4a02cc001001a330c6a180591df61aea049c055001a351402a800d07aa496c5f44055804e0bb425880930122044408d8035025e01fc0e380b3277a150c40b858d0412116c22e866900aa21c43c988391042431ca32412f89621e743d088210f2e2064a3290fb29ba116c22e826b06f6168c350882482370444013809305020242088c0270126024403b84b10896071c059811b006a1f941ba93bd025e4b6c235879f102e162422d845d24e216dc12981110f25046e01380930122071c059808f1506507c137807f16ae50e4617811b051232aca7b94b2851312841668c7684df009c049809101662a0c3d0879f103220c422e824d297616c42c6826f194e32ac56f8cac84df09bc9458cb484df07fc047941f0942160a0e3c46900ca009c049809b0121042e525920e8127042c049864282173e2c049c0930216426a08dcc7518162a7c617410ba4b6042a054c4cd053a0a8c054410b812640e2050c065013702d4558872305a6005418880a5014210bc57781d710b5024e234809300ca026c08d931702160b0c77781a52021046e04d846901260194013811b0f8e014496d857e823711a40328ddd00c2413c25483e5078a14b482584d91da1026e049846900ca009c04d82c30236496c98b8989034a3b3208dc09b0586507c0e3925b0235071e013809301360b0c92d81c684cf176c96c411b8942046a0e3c11b00c2056e9ed8ffe82374f6c6e2409b8126507c2348065004e02043ce90e50136) (ReplayFast.packedGroup 6 0x646a181b702f5006626393f7017a507c16a92011dda51e418782a301ca006412487f71116438c0ed804c85cf131c2aa80e505573bb43fb947881cb02f40724193817a10bca7e40b38046050c5c7819281270bcc05982f100d2024c0278d2d2042507c03482ab03623f445bb8aff05cd0aae03482ab063b038c7b882c11efd0aae0348fd105560b9a185c3c520c50b9e33290688557165c18e40b380d2024c02782e705e201a4049804f01660c2c155431d8e324ffc12a430b80d20c2c7d486631ee10c2e185808106274f6c071430b8f422064939906485e301a483042e79f9e3e44695905b25c6407a155d0270cc63f02059cd310cc6342a049c0bd012602f4059404f809e0bc40aac44d09c9038e16182e6809f4be425280e305e211f402294c129c6446c02785c709b614040aa814306a20aac6a842fb809e0be68978d5105560d5c28c4155894a538ca60847d008a446c2df84c70ff603fc26d804f004a4be40aa81431aa20aac1ab80cf0a310bc617882f380d24152178c06901c64be47e882e98cc64192173c2bf1f7d0b760348d2c81c7507c05e802525f20b749fb873b01c50b7605e802525f2131c07142cd896612dc6f440e3894a0b5490092670c5a0c442d6824b01c61db432542a785ba1cdc214831285470b74213831084d71fa41354291899614c41a54289894a0cf435c85c72859044e1958ce7157e044c3d042878b6a4b7a087cac7021d0a06254852d07c909ae256860d032a022a03ec2c31ee501a603e941f08d201a406d828884a33d041284069801a01a49ed907e80d301a4144424d9e8e42242898e7a80d301a4256807d0c5a18ac357941f0b7611a44dc8f41049904e61438f9a80d301a49ed828880d30a2400680691a6903662c58b7880d301f4a0f846901b612a4135852d07ca00346f780d904d600348058069031e2d8c78394e5058607042dc808080d300ec06c826b095214b41a584af07620034805813905863e740348f06827309ac006900b00fa507c04187a50f3a201c87290e9058e14b4254846925b204d42a0862d0b8216ec1ca86fd01c60f2409c932c81b301f4a0f846901b609ac03e941f08d214b40cc8b1301b212a416a92d9056a0acc31685c10b7609241d280e30d9204e41b68435061909ae03e8469040101d6871807484030b5430c8eed21ae51e4529820110c90946254862b064a0b5412885c10b7604d4316824d9dda038c16a82019f0a04e4186407d80fa0a220a3c389052101f6254814700fa14b41f28200846312a419e86b90e3e154203ec14700fa00341188d0d04ae36e2118c07d028e0934118800d1bde095e1728bb713e908c6254800d19822fb454384a1076234ec69c91dd097208c2126c14700fa0034126814f8042286480584a90762481c35f8d971b5636140fa8df31372071415e814e849b00342348cc1150e12840e3c4cf09520c74172949d0636470c52383d710e619420a3c00d028e3f620cbc4a900f622640d780c5173d051e03e8147032e003469a81a3001a466489981c119223e6425e828d142d065e12681c6828f023c254807d001a095c0e383b1028e0314840800d04f2402c25483b1011e07d4061936f0f5e26e44b187d3032d051e03e8147038d095e04784a900fa00340e39207076207d412b80c326de1ebc3e9825284af003403e81c70042286480584a90762023c90381f51f3a3b8c7a482bd038603f2129c0211432402c90380fd1372065a126c021175507466b3848713d5065e15e8ea71e0e3e8c0c18ba081fb008407e9196829f074422189dc81fb00849be89b922d607444ee40c38396110203ec197001a37bc151828904d6030c0cb82cd00fa03f4006824d001a053c0cc852d1626420c11fc661210d053e0068469047e06ac0a7902d171a043a11fc00d2102003476f8a671cf103f611f825301024b8497b879d050216c416388210a5a066494582e7056501f60068def001a0a9c97b863b058e02043ce90e100fa0944174825701f90ba612890e5104206642a08b1305cf021c980864a84a312749fc825084af02043ce90e526de070401d800d04ad08fe006823f1be90a0601d87a110321e74872800d050249cc84892991dc90a9e16083c685033a9c94c8f9c84ab12a4597425189520d2c326829b2695065e15192e9018700347a2800d1f320b34061826b001a37bc01d828119fe4c6a061c00d08d20a8c14480c3032e094481640c384aa09ac97f87a1103249cc0069083054e1554144826b25fe1e8440c845d0b624a2c2cf82bf27f649cc3ce882121ca01f4006863127b6074422181970186263499d8dee85b70cac40242cd878a0a22153c26b25fe1e8440c92730f3a0afc144807d001a18c422e93fb0b624a2c1e28f4921222e6484a84a108364f6c0618df3088631042cf898c821f00940a181ab01ae13dc8c28517021d0a8e0068fd904aa003497f87a10f2e0a8a0c9c0d503264b5a151d0fd19210a768a88424852345443154289801a41fa143cb5729ee402a140c00d210109be0489032835b06b4981426d894a18aa135c00d1fb1097e323843684b30ad431582432691095e840931b25323d1491b8ede84ab00347cc4253801a0932128c3e9023300942528118849b0afc7cc4247a5c6315211fd2e31b5508f64dd82238d1a14e434185c884231a341a5420981aa)) (q (ReplayFast.packedGroup 6 0x36e207ec01900e201640998cdb019e045c1e2831f03ea070c0108a1920164d4c07e8325857a3f6218fc3c503ea008450c900b26a6361475a8ee3057a0c7a08bc0cf00e204cc02c83c519b6045c69a41b7898e04fe4dc82aa8267016483f4117a10237bc3758ede81df0114252813f02664b1a067c0191e8a016602c8071111a37fc08b805926a603ba02cc05900e2045c0109353111a00640db8cdb14320f140fa80cf064a398c1a08346869b1f443e787cb21ca223a1a3c3c5111a42821a0c3c50b122b4c2d8928b0936110c1a04325819e01c40db8cdb022e0f140108a1900b212b4915852126a6198c19243418b3e2792192c4b71f7e0c9475d8f790386060c939881521ca43844474325a97620c4417881724e63a8c0c18894836f01c444681b721350b6625682d8836f045c9a98604819f01c444680191eaa045c9a980190cc63c6202cc071022e0164a0f80cf1bad01660388117095a48ac0109353111a00640db8cdb14320f1422682d500b23f2c7688ffd2096398c0c18589112a1f3c5e240598cc64d4c02c42d585aa3cd20dbc117283e01c444680cf036e411216cd22b047a51da0dbc071022e507c0679353036d033e01080cf05b10bee09282a2819f131c06742d9895a48ac9a9888d008a530423e84dd05f6446a16ac6631e2904cea71847d0ff64d7a08bc0710032045c16c832502664f6c4468cdb0682131c16a8d8b28721e7c41894bb07ba383216ac3471af60b546bf434783024c2c4dc85b50cbe36ca1a0cd8f1b3e3a64939881f0f4e0cdc9ed8d9282670c9416c8071022e2234263801907ba32ec66385b5026632e2192c071098e045c1ee811727b60c9416c8071022e336c2548019068e0d046d38ddb1b8a12cc2c48349858645e21a3cd951b1e3a646c994c129c64d3c0c484e70b62044c6b0432585b2045c0388155197d0b6608b83c5064a0b64038811719b600641a3834927b6223466d8b11200a2a0c4dc94bb217219947f94349a7b60f6c1a48181200a26e42a3942886933a94756818f15b10d1e19282d900e2045c66d888d00323a647aa93db07b63c3478181890667514403f4325822e0f140388117111a006419283331aa64f6c66d8cdd1622225441794ba86670064038888d022e336c16c832527b60ccc6828cd719fa52ec0c18390866716d4569865f1372355a192ccf50cbe100a16cc117078a045c9ed8071022e0ccc1928cdb06820d1c16c8f8a868f1e741a38181112a40ea1a3ccdb1d990b665ab82d900fd0d060388155022d0c9608b83c500e2045c199832519b60d040aa8cd9030634521a0ccdb02aa33646928d15038622543e780d9137234a2199c11700e2131c1ee833300e2045c66d80191d323cbc7a9949b269e14944aa8e2e866701c408b801902aa33a20dfc81924e5045e038888d022e06fc1998d4121363e9433185b52616060477594f71fc50cd65419179057e3fba199c1bf022e01c44468d41213640347d282d5831e0eea104c023041106fe16a941f037e40e2192d41f037e348216ac07105aa507c44681bd207a198c32f8fc5154e410216ac071003240e4a0f8106840353ac88c877a837f03fc03841bd898e0094067c47d0ff6033a08bc0191ea103fe2638045094a5304a71847d0b7e446c3fd83ff01fd041e2638045094a0094a6094e308fa4b1c2e3911b0ff613749af850102ca1a2c28c81bd06ae4b5a038c07105e5021e57194a280e3006403884ad283e0c9497c84250b6217042dd851b00ca01a48108ad320c501c60348de500d200641928f9300d20b74038808727b64182043c06500d2038c80080810f461f4c04383c520c1021e0c790631fa2072c2c4913a80e3507c16a8eed054a041c15a830d002a003c12483f900e24f6ca1183a107a610b4210862927fa2bbc1b6915122260aac288860b022e15ea038ceed054a0b5418683f9056a003c00a806500d208041d3808708420ccc2658aa722260d341e79435037e01c4a20860b24c218a2043ceed054a0b5418683f9056a003c00a84a9259e4b6404394350c96182c038433386660b0c800433397a212dc8bc41bf912206fc4df82c320050c9e2c6858920ed0c9606d82f2863f072c07e423f894a527206dc0db00d241920edc41516fd036e06d80690cc63f4206dd41f00d2036c830409386aa10f2027d28b20f5006694b823f27b6024c11f8cdb00322234263804f1a6a3e64072900b03b637d47728189066e1e7444a82a7878a4242027c093009e08fe00c907e83b708fc7ec417ba5c63f6a059c6651ab5006604984c7003202cc072888d00a201a4151817a83270f14850417b9fce19949e240e5a7fe0da2059c0930032013e1e28cdb111a131c155928b0b2e1c6421d804f0f020d5c35486e2809f02f494585970e3210ec153878103fa1aa44fb923c803300640498193111a0c7a00cc04f01260064059888d02f6039417380810f42206484d866324e63dda072c88d2136131c9fb80e51f4a02f42da930b02fa1f7ca7e40e5870a4c2c2da8fa48167024c00c81db111a011407280b306470a8c84d40b38166426c4c48fa51d0206441dd40e5911a039418fc60521350b9e0718f7705823e0a151c663166d076e049804f02f705ec446903d036f198c7e2417b911a039481e865f2081006600c8093111a013668786631a8900660c9809305ce) (q (ReplayFast.packedGroup 6 0x4dc0778103023206f466d8193026613920c9cabb1696053e01792b4826714a4295941f029e14a429584b3010204cc8bc879d2516161c8728e15284e3bfa08cc4c727ee0462077c071098e507c07781038bbe192420493f709520d2c57583d681df01c40738137098e12a4a0f80ef03260d2c1e2852b0a52055415f8b47020503be1e280ef28ce4b8c6df413780e2039c59d8119026e06f61898155852602dc11982a2826f12a41f285290a56507c2508b3b026e053e15f80e301fe3f2a09bc4a907ca14a4295941f09422cec08b8133a83e16c49ae80b7051a3f2a08bcb3b098e045a08cc313098e507c04087a1103211742d88117a5fa4aa2081c2bf01c63f2407fd35d063503be7f982bf25c216c494586652171039e1e281b6816f4ac48a24085898e4fdc66d84a90096487c16f8317010a46bc2f290d10c9e0f84954840b0b8e07dc091842280e33e94002807119390216263810280e3350417884c700d218c40428555096601c42f982930cc6005c073808f005e4fd494f8a17228a1e4c3cb817d03824394419885d28520b1c2c2864d0bce02dc7e382a3047e0b9a05bc005067e02fc05b80ee81cf01c43318fe30c6201a46a0808500e2005c1788dfb0aaa131c02582df235e434432781c10e52039c9638521132612cc43c84d281cf12cc4498f3122f213641618ecf29ee3fea00bc293096649cc2da922d103a207c40c938326162b4c001803100661f743c4879b10660b0c32f82610686134c1b880e7002e04dc30487bf0f82217c3f885d90cda0cba038c0851a820bc408c8117005e03fc95a8fef22da0b1c038411985e2046407e8a49213504666fd82f11a82021407f8043098e00140258a49096615b47f78bc125fe0afc92f92b525c21e948bc93fb024e000c01887ef0fba1624273825d1eba0ca41b880eb27863a343df87c102021e443f892850d460b1c207830081ff12cc2aa84c70122012c16f8317235e43443278f5d0816162456991790b620b0c314873f203102166a082f1098e001404284b7005e03fc2f9829328ce443c94f8a17228a197c3c9879702fa070416190e510662174a1482c70b0a080c32685e7023220241518f61202a10bc0774119a08642c411f900e81ff00bc95a80ff022f426c08ac813207103fe04780911fc503f670388131bb1021600282f11a82021484c8dfb05e200143a2408581fa021484c8dfb098e0b7c56f90d10c9e15d49638444810b0a4c93985b5245a20749c1930b000600b43ee82c304c20ca432f817d098e03fc0428aa71c15021616f91af15be43447b081eb010903fe702900f216251e417184310e7e0faa07ec4c701fa03fc25288131c0e42b4081c2df07ca43442ba864e81ff376418b904481fb131c22b809105be0c5c868864f215a15dc21140ef84764fa418640d3a4f2437205bc43b055501c642e876125b901763318c6280b312949fb94791dda18ac0e990d6809b00145f7401986a6134a002c0190d7e01347cc80d3078a0134840807100ba02dc077801901a60164446804d21064bfc3ce90e10f4a1f7415f828121ee00148ec8ede81df01c406980590032139422683c505020174446804d00023b2c8188fc31f1240cc0c081c5057e0a3c04187a50f3a1f748708661265e40dc00292472515034e026907e816f013400c80011fb101c60268d3480bb0164446804d003200fc00080ef05020f1402e80711e0e3c5c67687b51e963d2414780fd1c5a008c05b8243003e034c5c1811481fb3a640008f170f6a113c8af40ef809a00649748f46816f16d486e405d8032013402c84cf25d2507c0778f2c80b30bcc026c04d0032016402e888d04e1017602680691f2501660008f74809b006435f801900b202dc02680fd01fe2234000805d25fe1e843cf8819106249cc5d292ff0f4220649398665109242a202ec05d0b6a3f9a02ec1ff26162b4c02e8181078a3aea07fc04d01fa006405b81ff111a507c26780ef01fe4bfc3cf88310cc652ec825866510924142077c1bd01dd03fea0f8001099e03fc0de8fc481ff07fca0f80ef1f8903f607e804d003202dc07f92ff0f4220649398102820f1d740514103911a4ba47aa40ff803200049748f1881fb02dca0f801901fa4bb40de8f2e81fb02dca0f801901fa198c44684cf25d23cd4077d2c7089a03ba07ec0b7003200049748f1b02aa3c52026c0b7111a0064000804c81df03fc08340cf80023f4205bc01905ba033ca0f8069016e4bfc3d0881924e641942509060816f0064000807100ca0b740678059283e01a475980b7287212843d081bf1fad033e0348019283e033c97c84a12045033ea0f8119038e408a038d2e90031016600c89cb00e2016400c8281019e223407790ad1a9a12cc2c4833481df49cc40c88330cc6000486a40cf80b200641408069016e033c97f87a30fa60b9408a946f038241ac801858903b5033e00c828100d234ba05bc06900023f4a038c019050200042678071111a03bc82282810c0501c6140806900e241b497c902280e317cc331941f000204647e0405980320a0405b84cf00ca03bc05b8065111a000416a8cf11eaa49cc40f87a702063c6a00cc01900e201640998cdb019e045c9a98021143213941e2900b0a4207d407e8ea71b563e747b98183038613041a6825281fb01c402c813319b6045c9a980fd029e) (ReplayFast.packedGroup 6 0x172c06982430b62016c304886910da1f643cd826127ea198c7df832b1ac9016e256922b06fa090c5d9845701fa016c5b440e78c8a435c15b40e5818a476a069c3450df62652063c005002e000c014805d034d02ce0168003095a48ac0598085002a2262059c02d014f0b640014085898e177c32484790dea2362038c62b22824ff2031c5050b020654062405d93ea000a02dd019057a3fba016c003283e00b426393f7006312b40e98424805b131c9fb8003095a48ac29a8537002e507c002862b27fa16c48a886af148a16a432682c712d200c401687611b960af46de402d852a4e0a00bc003000a005ca0f8033098e4fdc256922b27fa0ee431586af0e4e0a44023805b005a31f4a0f84c700b100b629c84e10b62131c22b822322da177c1638479005a117440a90e5283a301202dc4ad27fa18ac357941f24d100ce256822e802f000c00b8115000612b4915941f098e4fdc9fe83b90c561abc3938291008e005c0188059047900c69fb941f03a614d452291510b5219341638dd9096e00bc04a87ad0f2e443c8224017a83e131c9fb84ad24564ff41dc862b0d5e1c9c1488457002e4aac1114017895a18aca0f84c727ee48ac9fe86af06c62912001c0171f32005c0349055002e34d403193db00c6017400b80052556000c15f8fd88007204c26385df0c9245b416385f30c6202043d087971fb232440018bb9005a11e2001c3ab192202043d287a10fde1f743cb88191fb20a345dc925f23460c04001803100660ddc86e825d00e21a8c3f987f10f86199c3a384130836445c3d98afd0756324404087a50f421fbc3ee87971032015c02d8003024e437412e83711fb20c0420680711cf21a8c0d487f304761f0c2b586670e8e1662038c0eb08b640b2031c017201601742ef916d0be60014034806300e203047ec8085051a3242042cb570f4a1fbc16182c70c620c0420b866710e2218c4be85d70ba609142d190dc80e34aac02e40639492017600b806300e2017468f80171a762a2454380e71a1a04dc3308d3e80c701c49ed807119b6017400b800520160b0c031808503660ab406083c509ca14ac29480a70166062404189510f3a14fc29d8fd9018e1984069928b200e507c9ae40d39bf2225484a40c79bea225484840b399b63b7a053cecb1baa3f0c818818928a2047a042c0e700e1018e03884a9014e001404280c7098e03941e284a905ca018a042d41f010901c603880171a6901c60028071055a005c0d980b301823f6415f896e8167005c03880b3057e3f6a031c4c721a2193c0f08062816702cc0028071002e06cc25282e504b102ce02e8017205901c600b8d35002e0014648801700ba131c9fb941f00e20b0c80580b3205a129433840b3a05e1294a4e82aa80e3017400b9083205a129404087a10f2e0a4c887800301a5017600b800500e201742638d3b01ea343405982bd078d02ce0eb8bec80bb001402e801700e202cc6308247192d02ce66d8c2d14d24f6c042900b1806062419b879d078a225464a405d802e001403880ef0366336c22b805d0b6a519c91692e3261636e49c1802d1d6a06040c280e3063647948ce8f171ca2115410d88c680bb001400b807101de336c7ef8ee525fe1e74872805d016637d202ec01700e22e7402e40efa7b6402c161941f010a336c040879d0f42439440c92731bea3b94059d427054d01c600b8d37000a005c6498071002e05ec8414071802e01c405994671be102ce00b809100e3012c8d790830b6a49cc40f930b0f4e04e45528f46802f01a400b8f93002e340c2638071283e040c00b807101ce02cc7d484c727ee198c7b78fa9283e04dc15140b380e2005c0738cdb1f5212a49ed89970cc63a8c0c4813c80bb0f1459d84c7095218b40b985e5254d013e0348005190d01360e5818f01b1005e0028069002e321c02780170099013e2638071283e040c0388017000a02cc084805d078a013a02ed3db19b6038c040879d00ba03ba084c0e700e103d61e2813e81df302c61a944b18e902ce0388cdb002e12a4a0f800516760f9404283c50a5614a402780b30966507c077866318be4d7494591851fd6305c2c3810881df507c63f8c6926ba4a2c3328cb4816701c4002941f010a005c66d80b301de31a42da930b03124f6c7df40efa83e0afc97085b1022d02ce61386631869013e6338663195d005e03480171a5a01c4a0f84c70206013c259807119b6005c00280b301de03d40cd8119029e29fc71f8a80829f12cc66d941f026e053c3328d0e81eb013c07a8070829f332c71f8ce0826f4a2c2e385bf23fa139208cccbf1c7e3362059c04f002e01c407780f50166198ca338cbc81eb15540db40ef802e01c4a0f8005010a03d4059cd11137202ca027c0170bc201c200bc071283e01a40778017094204642f9813709664f6c0a7804f22f1053e2c390211d3e41a209bc4b301224f6c071808122f21e842c285870f2e22146f68b951fd50466034807101de0c2a027c2c324b63fda00bc0ef00e212a40348119002e0bfc02783e5037a04da027d41f009e0554331831d16723f04099c7250b89013e294852b283e409c5c08fd726ba013a00bc631002e0bfc7eb82bf25c216c4027c665009d04660778071023204ca09bcfd7029e37aa099c069078a3f543319072823303bc17f807081df01c4a0f84c701ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1207ec1990a5a0cac0c880f584622732077c003210903ae1958ce70fb60992073d02d01cb039406380030cb240fa072c0030cbe196485340dd8cb2351a06dc6592145034ea13884f27d5031e2f98090817740cc329903481671254313404f809e266c3a78998814f10443ac409582423d7a042c469067100de2c480368023507c008407188f61182034c45f130901761f781fc80b708a411a854e80b3030c52d8d9680af26343ab899a809f1d8c3aa899e80330064805404781ba007a019ca050e9227fa016c6cb06b9005e00b900a803334dc0c88e7a802f4f8469b400584de34ea001c02d27b600b4034801700323e440028003201600cc212878724b61704738833d065609447e782bd090a283a019c017201601a400c8003005a0f1482c8005190a3e4482d82930066378c5398f3b24263f3c15682bd03a100ce07a802d802e01a482b801980060064a0f80568033000c256922b002e0064016812500b62e24084402d80060064a0f80848033001400b8c91002e3e6c0018019002e0014016803304be00a46f88059205d00ce0018019024a391c00b8005005a06cc156804b13ae00cc2b381030b3a05345289407134d00ce019804b000600640928017000a00b40d982ad095a48ac22a82e523ca003c12582b7232e0b6415483d907a215d42b485c90d5205448474033800621bc00cc0171f36000c023802900ba006400b900b000a00b40d982ad095a48ac01980e506fa09ac933826d04860cf42d8804f064a2da2027cdb91ada062c31a4047800600b4a0f805d00320014256922b00660df4069800f173e465c10b822b05b20e240754033800600b40594019805a017400c8003000a018a00cc01700ba000c256922b0a660064016900b0066065400281b3232e003c15a82c7009e011c6ea404f805e13049fa87a90129011e6fa8db90b6a03ba019c005000612b40628b9f02da022a016c0171f36000ca0f8047095a005c0198e47009e06b41cd8103005a01647658f2d091a399a02cd467211500ce001941f095a131c31683b90c5648ac038803300b2088a019c003283e00cc0388017008e06540168883049900b600b8df0803337cc81894672121005e00c8069014e000c00b80db000a314c0168f71283e07e46d480bb01ce3e1a00cc005014e01a464380170006036c9ed941f03f2029c0028069005a065c03480a7002e000c06d802d000a006405dc0170006036ca0f81f9000a359a00cc1a3005a0f14a0f81f9059a02ec00c828d018e374c5398a1700ca07048cc9202818f507c0fc83c5059a00b405d8019034614b425680c7162629043328dec818f12b40d1820b011500660d1941f167236dc7e08079005e11246e3806515fe1e1c7f58e4f0b0e0062016d41f03f20f149098f4100ca26e43c38327005a031c06193a081b7029c06d40f584ae000a063cd6b1792360a053c003283e005c02bc4ad2456131c1e2862d27ee26e495385e5140d005e03480171f2a000c02b8125283e12b491580a70212016a053c00300ae049400b80051f52029c32f8c5c814f029c00b8fa90006015c09282a3095a391c0d6804f073636bc7228f0b091a3aaa053c003002e507c023805705f63ea202bc01700d23e540018057283e01c202bc00500ae005c62c40578006507c02b8085818e021202bc003095a131c00b941f000a029c136858102fa2cac7d781d31d5627d46d7802f112a1e4c02b80590529029e00b8fa900061804256922b006618ac2d8823d032a3e347d78ad31e15005e002806901fa322407e8003283e03d40848069014e03f4001941f002e03d4256839b1c8e01a40d6804700ca39d476d848d1bcd03f6a0f80f50206000c07e8109895a132c1a5852f27ee051a081c003095a132c31593f7040903f600184ad01ea132c1a58389002e507c002862d0e42114c2f286490ae2122c23840f58006005c09284ad00d203d483590710966161c32f906d24b618ac81185b1107502ee05d8de881eb000c00b8125095a48ac02d804f0645016e26385df140d013e26381250555005e00b804f0006507c038805a81df0af49c14071895a132c1a5838927ee01c202dc05d002e000c034805b014e3f4c6f380e724b6408a073c4ad148102ee2568fd514824092053cfd30cc641b202dc069002e01741668003095a18ac2d8906b1bce016c836925b20462b4c22e80650176272202dc293142e29cc0e7806510963b6a016cde927463b7200bc005002e000c256805b07360214016815880b7000c00b805d00b602140538029005a12b491584c7000a4df48cb837d0bfe499c062822b0452085c00a833d18de318c15e80e709c214e41dc86f91415039e263847901ce277c64f4085895a48ac26385df010a192400a9414814f029c02dc05d002e000ca0f8005018e018c0168017000a016c002848b055a319415e829513d5031e256922b0a6a14dc26393f70539016e4cb8c74805b005c00184ad2456507c002802d00ba016c1c480c704b62a64069800f232e08ac10b80eb8afa01c2069c0c50376022a063c003002e02ce02e80050bfd01c6148807080b7001400b800301662ecc01484ad245600b402e84c7018e034c072937d232e4ff41be822904560ee48a080150a72138423c80e70efe1b3402d8d2305263fba02dc4ad24560df4263801527fa0ee429c84e108f2) (ReplayFast.packedGroup 6 0x424c5d18ee715fe05f41994117a5fe439c97841158006421432b908282273f0c82e8dd4813f162478c406f807e01b404f806f21de43c4267817906c2087c866410783520902081cf1918c604b472940fd8d9211da072c00d1fa1036e2c48f2e81b32fec0e28bf8817713042928183069a2f1203ec4e700f902be0069060814b0034739401f808a137c26d8aaf003d027e01f80b121de0292045d385020902260c689a2810f43cc648407d8322044a036c03f016201b2034c4a528c62c0202bc4a529c601a45a7404f8cb23fa2026c003214d007600280030cbe196492d90a6800b001400e90808093130c9ac401d81b60016002804f01fa045400e8049009a015c02cc1a30a5a12a45e5808b23320314899809f07d9015e805858b00061e1c02b872b097e196c75a87851ca1015e2c58fe11dce39f41cb9364809b1d1c0444049809e001407e8115003a03bc39584a90e8e000c13f93db2016110c24d8a1f0cb601f46864043a4fa2044a1c401d822a12a407e858b009e00143a3800327b6402c20c801d26a61e1c021872b097e012403080af26fa022c00581a300ae39c43c28ed6809312a4001827f0f0e402c024852d03464664118913315c6528c4e78a1f078628ba024d00b0006386c02c81f502060362021c787193239f40c68116803b0454002804f01fa013404380490a5a000c9ed900b0176010c8a5801c808712a43a3800304fe018439593db201610642c58043031e041c072811903d2047450f89c1045a15140b48a1514560ed450d411d8a5a402c161836909923e4208cc11913c5039613f80e5147627444f38169043228dc1d98a34820f402c254874700c21cac20c858b038207340e494e50b3e041a08cd00b0586514c7c841078382000c13f8001011e0bb451d814b1356266c1848307140628b4868826906f62dd41654049a7b6000c80580bb00c21cac20c84a90b161d1c024800304fe28eca1e89e7038a514c76b4087809e03f408a80050092021a081c4a904fe26b42a2862c81b301640fa80d921b22792043c00327b6402c05d872b083212a42c5874704fe039451d8103010e3302081c0c1058636aa06cc05903ea279a05dc4190b1634f40c780c11bee000464c807f0f461f4c5bf8213038207140968ee729ca39f2026c115095203f42c5804f000640d439584bf27b6402c02693530f0e31e4733818d0f0a03647658dd503460682026c04f01fa001408a8003206a4f6c8058b67283e02ec02680610206407a026cd1f031e375402687d10f3e041a043c1cb010e279a08bc0d926ea37da08ac04f20fd03660e594c726420362083d3ad1f1103f6002804f1e89039613f8a26809f1994027409596762e12044c59f01f9015e00084c9278e222408382d7287a0d5c09190c1062a50dc30882ae809f013c25480950966161c00287470006196402b80e51a263c7c08a93db1f7e126c3c380891cb231ac096818d0975045678f84b30b0e370c0e593a118d6008450c8fbf03962f2c5d5817d1d7a0364292834c81cb19642c38747000603942548109a4f22b4a07ec4a904f5039667b935310ea1e1c71b80e526ea3682072c44900f200bca1483531e21015e2548d271e6e3f349a98c810f0e39b40968bc91da6068c04580af1bbe00bc196818d02b5013e00287470b3a0254001865901ca03f47f88659023a04242c3811d0e8e2b4c2d88d4f095a02bc432827f009e2d64a0b80568213161c3a38ad30b6218a48a68d47015e4fbc1ef805681fb039432c8d2726ea3f32072c6591fe219647af865901fa12cc2c380e481fb32ac9a98d4681cb134c41790e5298e382204ac0e5012a001407e86590cbe507c0018109022a12cc2c38003022e063c8bb4117801a2d948048103203904564bc831a8213507c58680651ed2040e264826681fb19640728095000a000c79b800d2052136426485b31da5039632c8095000a000c7ab93db1c022f6c060c04d031e333204ac659000a03040018fe90966161c00180e5012a45da072c0031ebe136454f8ef48183197c001904701223fc2002c0c10cb60394002809b1fb1039632c80c181de199406040dd80063eaa060c0050006026c7f440058006001406e80c12126196c7ee40c181fa196c07e872b018212b406e80050e8e000c7b98fdb035e4f6c7df826b15e201ec13f91991ca214b4901832b046208840728a15077e28ba07ec0c101ba00140018fe11f42040c0d7920727b63264805828d057a2bc48cb807b1cfa003c296832b080208c44f440c18212196c084872b01ba00143a3811527b63efc6868f7301c62cf46dc941f097e000c040879d21ca512c75a81990a5a0da426880c1008a045c0e081d9012e1d0c16382b3074e03f4a7a84f909e2443410440fd9f7e3dcc07e8e50822f14b40cc8fbf1ee6000ca728177046239449b1819106562732060cdb91a1a02043ce944b1d6a14b487280c118c2436c07a82c703820acca7293631ca206444b04115800a03747ed410981ba00140018fe11bee34f42608fa1057e4bfc3ce90e5020612a49ed900b082e512c77381090382025c16382f504b10426a7281771cfa0e540c882da8207000c84640e78006380206dc00301b503760028659000619947f440058156001469a800500060372002c0e7018e001207ac21d010103960cc852d01e9001607280ef0ca6)) (q (ReplayFast.packedGroup 6 0x34a0d848d058e3b240d1807c824702bc0068de50052129c9ab912700ca048c052800d011b123476c406f8102023425690391bae4ecc9098f2f1cd23e2c092852d00de04d40029040824b12dc76693590f561edc9ed87c91ff10236092808d0b4e048c014920d14322c5c6cc84fd0266384c6bb8dd11b6236342b18342826719546ba8d8b17920a64706408d811a048c2d384b7162e04cc014920d096e460414c8d86826704b470e8e850c1e390a046c029094e02342d38029241a06d40d1817d1d3212dc14c8139026603344288f52827338944268f0c826738d471982930186285a092d09d1766195484d41238052129c9d840818006020208ec4c90096514c3918a9f14c2111c54e81f681ff1324a298ab124a60da2079c163207d0206040903901e600144dc904081e7003414c90208103020405ac00d24b603cc8334081810202d407ed41f167613241b48133024900d62518725036200d205ac0b5094a132402594532462049492d811d024502d6264804b28a61c8c92d92c7088e15ca040c081016a02bc006852701f2496c09a90790cbe41f205ac08105321314a0f80b5178e047a05ad41f098a496c08f86551785020604093db016902de36580fc816b129492d805b016a134c07f802f1066052c3cb8b21027a443c8594081810202dc09c414b90661e5c41790e510ba4fd41638283061a2eb418740b7a4b6016c05b40c98192195432f8e16816f128c315862d0b621c3438c873d01ca1b7409e82c322f202dc2c28293071e42a209eca5d1f5104e692d84a3259e04e432a8b1a827300746ad40ff9c1219547034081894a016c315925b0b6203fc09e8139010245e43ce87a114a243943cb814b10ba4fd41638283061a10ec4c9414b9b5e381c14980b6827303fc16181390caa3eca07fcd4f0caa3532065cc5101960e8c27a84ef06760d6407f4147a5062b2438d83e6827f030c4ba413da036195480c41399f520b0c6a640f181e2394a09bc00d19190496264812528a5049e0018ca281b3030c06c408b805643ac1c5808a8247048c53081f682470d9c0918479042217aa092cab124a64b1a08fce2b258d04765588171258d044e32a8e34802b00a493384a7098a4b1c1d7852f06fa0054125802d0d2d041e12582b48203291491b40f9a4b603ce006865520c903be00180b081cb007480a40a38006368203ed1d1232d01be2568afa804f009c0f94069898a07b44ab405b89660492023c00d204501068738b48802f011c00b80410006013a023cfd90083005c33280170cb603ba00cc65d0cc6384a00bc0170032000c09c8fea8033011c00b941f00060104072801900a9011e0208017283e011c03e8019808a131401685950031011e08a8017a52e005a01cc4732912011a00bc0171fb1006623f8957020e521a00bcd350082016c0be8017156a149c8058b130145005e02d8041211e005c0be85950e3610cc3c0801925f22b3a00cc0170e361654219877d0e721e040be80f9200e00648e481851cf6131401181430476077c4e3803902021aac5e74019a5da000c8468019057e3e6a02dc04120fe421c55a900b0b26149c254800325da2a5c38c8b130cee06ac034805b1dbe39e408f80cd09ce1e743d090e50f7203cc195806f1f2241746d5406f80063e82034d2ed156a12a438c8a9709ce164c33b829920160b040018069023e000c3ce90e500de07bc17741078a2a143c2ee85e3085607ec0ae4019a0ae09f46f84017802e44ac00c40a383120644774912b1cfd01be81a8113203d01b60a1810680d33b9c76b827d1b09010694b8041004a4be400180a3283e01bc08e8feb0b2e1c64803806909ee13bc27a928b08be16fc9ae91fd0d1e0da403684d100b7016c02b411da5f2000c08a805700b6346208ac0030cba02c6006906680df028c02092f90006015400692f900de045c174406fa5f2000c0a181150cc6003432e907880b7113425292f90b2e1c64589805b044a21ec6a8406d816201b4113806e8147028c7ec4117894a009497c847d2982538c2e3801f0a01045625292f908fa5304a718d51008a13cc2df90c508ee27f41b382f88147010497c811480830104687804101460446001850c814734d4020c0411fd626e47f140418082000c08880a3001a507c08b865d20cd045e01f80b108fe2cec8b140a3823a028c14b4111822e04447f58597110a3f12088c11700820444093903b0082000ca0f81170222049c6eb8b6b208240fc1648aff02fa06c40cc8a5525223b32093d41f026e2ec48528aff0b2e1c640d88127201d04de00181370273197485541378952507c2cb87190c26401c33b817d036204dc0938dc8826f01fc3ce8719200e2254760812785824a2c14d82548223010408b81110231049625b86888223000c08881210caa42a2090c5971109045e08b8fe2823b045c020800300ab01547f341198cc640f208bc04101af000c23a40a3808201f6001865d022101067ec9081022e045483f8041210e165c25487190cee401c01f80b117123b7c73c8aff0362402c160915f0382028c9458f99093a16c403e8548808300fc058802302860c648f581ab01ae0f2c23f86170a2e4a2c5d481dd046e01043bc829e822f421c7ec811520fe37bc2cb8719200e046484082c90b2e12a438c86771f32045c76f41198b2e12a438c86770006) (ReplayFast.packedGroup 6 0x517201bc097009e009c01b852d00aa068c03384ab001a08bc02d4067808e009c04b80370a5a115c14c8135019101560018097006e14b40138055001a016e09b8659026a323a02ac097006e0154027802700ce310c02d852d201e31dc07f8135017e2ffc80a859f01d9016e0138067009e015404b8037188614b407f8135017e016c5fa865917ed016e04f805b011632c40608cb68117063c03f87a30fa61e748728659196616240e5808a813f303432c8c0e80cf0a6404b40378006011c013804f00aa025c033800d006e027c6434037985e4dd43c38c43180a328c60e8c9f14da29bc01b409f812e019c262852707d9019e001800d012e01540138067026e01946158beb0cb2001c6478c8b0a4e04d2033c047004e013c02a809701b20a6403380e5187d019e02d81f5017e027c5f08be317e62f740c18525038a1624033834d12ce258c1078545078225aa04fc05b015601fc3ce87a321ca1f4c074809f18662fe406185890115027e03f879d01c2027a074cbfb1d32225462340d98006009c0278055012e036400680ff026e01946158beb000e322a072cc2917ce31dc003900e81b30a8404bc0271939022e04b820f058e10341884067817e07d44a780d9188e30cc0e18c0880ab011c0138067011601540cc852d1626115c064c0051949022e033804f24260154033804f004e022c614900f17ce026c5ff81cf1b9a30640d5891301c902ae0c48c2e81170154033804f004e011c05584a901164b3c5fb40ab819202ac04d809100060eec0708c5a8193026c0d580910006244c0b7405580ce013c9098054815720dc5f0818717bd01560238027009e019c14c82a10006015203dc4a90a4e06ac55b84f922fa13c4386811a80cf013c033804f004e011c001809b00f5027e6068895196101ee5f880e1195501560068beb01c23232027cc63004f009c0238457009e02ac01380c901d2011c001804f00aa01ec08480e9019201ec38c84a9173603c402781f5019203a401380c52246040c0a68fe5013e511c4a48d7d038a364203dc719095206bc2cb867700f503c6013804f008e115c05580e9004e013c064804701e2000c02a80f70213139c22d88191066134c04fc09f1fc903de38c84a9084a16c422e88191066134c2c293fd0a9103c606494cf01d3009c0018fe9004e013c06480470ab6000c02a808d1a1d02ae0028fea809f03dc02380270192013c07480c504f2448c081814d015603c4221849b129503c62548719152e2184273817d08b6206c40f87bb0f3603c2027c527000606bc589804f1fd503de00180271fd203240068027008e0a64685876f0ab503a615080c9804e3f8a053c0ad13ae1324050c3e31111022e22b800480ab12d42598ff4804f01549ba8055004e011c22b941f00060a84050800d0116211c4dc832709a620c405380050149029e0068457000a34ca052c79f102e01fc22e818f0b620c6c80a40a181160282046c7190d5a2212045c08b0103000c040408b89922cec1334055804e011c045808d00aa029425581091bf902969098d9880ab02340458027008e507c017878700aa371c741812d12ba03da02ac7872426029490980a70a5a068c4378135233244cc57194a325b24b2402a40a7a426115c74c80cd24263a6425580050c5a01ec38c817d10a23d9a052c00308ae2b0c71b811304ce00145c98e38811b009c046800d05323792046c0270116484c3c384ab015602340d1919923720704a1d812d15f60292046c00d05320234739408b804e011c04581230122000c02d80c9017e029c07480e11b4252ec418879f00fe2aac0c787251ba103a600186551c1d029e001802f0ed205144e481c108b611742d8928b0242371c09f94e50caa029c71b80e9288d048600186550cbe42ea064c003012217cc09080c8824b19547d541238116009c0238457000a04764dc8d488117009c023808b0122000c3b785f30193032404880030caa048a055c29900c9022e04580a98006351a045c0270a4e022c00681350cb234ca045c299004f009c9ba80030152009c023808b1c0a02ac2b78d9a8117011c054802f004e02ac08e808b005e12b403c84490c5616c422e80f7102a20648728833028a50742698637040e1ef42ac8f5a823b3d7c6e390ae8153011c01380a91bf502be25683af084a0e0c1f640a9811642740069061005e01e422484c5084a16c422e881521ca507431b87bd0a420fb2045c4b7096a3822013c0030116011ca0f8d410136009c7af80a9216602bc2da8fb2815f4c2c569817d025e060485791bb1de902a60548b25024902a600680a920dd009e0578027096a026c08e812588ae00144c9917909a620c43cf881700fe11742d88125031e427ca2e900c824b3c2c7b082c328ba3c9a08ec00d01532dec16994531562291c0f581f1267202a4a2f91e310b609d2013c457004d022e023808b023a38040488123a8ce3eaa074c0e922ed04766a3808b808e03846a04055805e1e543d593f528d25072023c04700aa3f1203ec029143200c41b4926728160df202ac00300fa011c02a83211fd101f67f1804780fa011c63d4081a46203fc14c811c80fb000c0238c9d1946128c92d86590caa18b438c8cb480df16fc04591fd02ca2b5a023c00301024dd4040806f0246011c0068dd2808f011c255800d276639949098065025a))) (q (q (ReplayFast.packedGroup 6 0x61c1ca82b120150036000907e801700047ec400780023d12002cd3500030014000805a800b00040148007001611fc00289a90bba1324001800d012a507c0208368800f00040774005805a000632e8005001600540008fe2800b197400a800b003a00cc00280190992001c00085b31d6d007632e800d0016033c00a40198cba002c00a800105423f92002c65d0032005400580290002005c032847f286e141c2648085000a20f401984b5283e0da40088f010a4214b414d8fbf1d324a2c19b8feb0f3a1cac2c385648033002c00a8001002e0a847a940158cba00cc00c80390029006600e80050032376201cc0c70051007601c855509520014967801d1c0500e60028039053237f2019c00b00661afc32e800b0a9a00ce00280330bd100e600680051bc900ce002800b26a6330a014c0030052429c01480330006002c000806a806700a4016c00501cd00a632e80050016014432a87fe802b36ec002c005002a00a40018039005a16240e5804d25fe1e743d190e50fa64274a0182f716fe4f6c809402d801a005404f8003011a4272002c015000600e484e8015005a00a4023800503fe000c0058033004228648519013039602ec02c8ef08073001400a8038805b0054a0f80030016012c0778045098a00b40578d46809b005406e404b800a005401c8663009900160278015005212dc00c804b00c60154002804709a620c455587190149018e00a805a80ab013c00a800d011e000c048876f0cbe0a6483e404b802a000c00c904709520154002804a80ab000c00a8019001a0a64814404f80164d4c019c0a9002b005432e8fe30caa023c0198091002a006481c4033802a0e3400540158cba00cc02780151eea19647f58719096e4f6c94580e30b6218ca019c04f0caa023c0488015805200cc00a804f0952196425b8019259e4f6c7c783492029013e02a8277009d01560059353009f196408e4033853200340194047800616ba01cc0031fd100ce25492cf0cb241a2014c0291ea212a4032801905324b3c0028f58805300cc047800b002e00e42f98091006600e400180290032002c00b80bd001a507c32c804f20562dcc0239292809f002c00b82a5017a4e9201cc04f00aa00e40058017017a12dc047941f00060244939865f0b6a2064985883302fa134c2c290ab08764e9499a815e8073013c04786550071015600181251f51013e00c800301e5012e96790528073002c0488016806700cc0018f57001600e49a98033047100e667780338066002c00b9353000605ac025800b0032005c9a98005017a00e2025c00b0a06005a023c2d1059e11fc03a40338016005c9a980031a8e195432c800b002e4d4c05e803300730a949d28d488067002c00b9353017a507c54992651ab500560ff8019002900c6a0f8023002500a600c903e802702f42178b430352050c0f280132949006600180188027004c0854019803202d200fc72500022ad421781b114260fac065801f06d60d641b2867d03fa2d0c19d401f8e4a10bc50981b107d6032c00084a3021e00d427a801e8033507c00580190946009e23e8045298202dc2778a3f0e1a18b200fc42f03622cfc8be81d512e60cea00cc01f003203e2012c04f0b31007e058801980164be400c801f01163fc200fc65d1fc600660058027283e11f425291830b8e16fc02b8b4f008a02dc97c8025003e006434b93b5225e46a4182927b056d009e005847d008a1314239850f283e02dc2528117075e225a00cc44725ea49fa005c00b007203ba005c00b0072049a00ac0db2075002e005941f0062009c023803305da17fc00180670052018c12f80150cba198c00c901d216e3a5c1818efc8067009c023807100062ecc4dc85d48063002c001941f1676132452383ed00624b6403e829b00a900c60058b3b014e13241f68a47009612b4001941f004e011c17680711a460ab404b80310052499c050868d0b36264c2f589ed08f2138428c853906ae1b941dc86f90dea1b8c50089f3140600cc4ff83b707e20e6434c866e8143132459d811e812f019c038c027008e2ecc001843e8017002c0388027008e04440178663256a3ea2038c00b283e01c40508027012e011a050c027008e2cec26492c7014214ac294935d000619949458d188143000c01380470cba022e33190b280e3002c033c0270232011a005c027008e507c033847b0cf2002c05b85c3263e13b406b807113a613d496386970e1a02ca033c003092d010614d92a88073009c32e8046806f50e40e18040804f00e401393db0cba00da02ad27f03e5009e0138c9c8073049c013c05501de019c9ed808b00720154033802705da028405580c5014611742d884a9173e18bc02c83308147000c40c89531066028ca5d8e0e815700e4045805500ce009c0d780030cca42aca0f80030b2e4a2c30985b10032348c3a640a18532019a01cc06727b600e2045c055015500e604584c91676019c01382ed283e115c05092d906d21e1c02c837d0536003c02584c90006122c01c408b811601540018d1d00ce009c683828d057a4e0c2d884a90006199431387191ab902ae04580a88143132405680a08117009c0458114813f000c83340978cba039a045c02700aa019c332808b0006023614c90a28117000c259808d2155019e02a805b8006427202ac65d004d013e0a3871b0402) (ReplayFast.packedGroup 6 0xb41618063006a004a00ec007002e0144002804f001a4be401c8027163a00cc106805a802f005c00a808f018e0074019804500720164002804f0c620054047802d003e001c37580550532003200fcf9f0046055c22b941f017a050c939881f0f4e0cdc0318031085e2aa400981a914c20c6c09480fb118e014a00ec0390076007a00bc0170076007401c801fa4da00b200ec015011e031a00bc03308ae0054002808f008a005c027805900b60074003800f1312003406089b900950076a0f80bd15ba48a48c84017802a0014a0f804f00b2016c02a912b13e2001c4c4802d00d2063c1618287007100560028003009e0134a0f8059002e002c00382c9006e016c01682bf25fe195c13e879d007200cc8728069272a0152008c0290022005492d8050802b0044028801b002a009402a802d00720a4c02c941f005e130c8878a73142e1e4c00381cf21ca01bc02d4011801a015400d84c3000a00441648153057e390c00d801109860b240a982bf0582007c15d801c803f48fc3d584c30592054c15f82c1102e00dc3da8f810e4a0c6c2d8845909ce48ec4a6858501a6012a00ecea91d81004600881c1039e0054a72805a802b0014027401181ea00449ed8bda80230b0c0164005801a0014003918b0f3a43943d287dd0952004401990e9058e4f6c15a862b005a018c12185b10586098a008c29900aa1bac02d81a51372018c060804a800b001492d8010800b00442f9808f00a20014048800a800b003400d84c3000a00bc88082c90f56054c3cf82c100fe0bf40314011807200541638005005e007c031801d28de004200fc19100fe0014017801d805a1e843cb910e8037000c02640158006013400d8039001a001426190db0f5a1ff456587ab0f3e00bc0058033005a339c031829901a206c402a801500b5006e00180390cae0132008c18500fd00160148003009a00140288017002202f40018057283e007c0064011a5f200e400b80bd0006015c01985cd01be018c016828906560b0c5088f9f0bdd0016014801701be004414182a5007200b4002806302760032008c00d005a016405e801100e62cc40a481410041004622b8a8324e617cc40a881f090643843d38ce700c60a640d2805525a6016a002c5b5058603aa000c01d001a0004026801b00c200cc02c8005099200440404005805a0184019800700c600f49ba8004807b132401e80fd00a100f6161818f01061e8440c805924e601ac01c401b8136000600d8005001a00b4a67800700161afc150878700aa013c0a68001007a0af4031827910de06e45db805b013a05fc0e289a0807b00b40058029051a015402689a51c8226e43a1812b0095006e00d800b009a003403385c32516019200dc01b0542003200dc00b00e2001c028802d009a01540068067097e01e401484a925fe1e943d187d3100e1f743f787a1057e507c02c80470082010c02d852d034a018c20a818f007e01b402784c9065600cc40283cd007a0e5437e805f00ea0a2c14292ff0f4200f425487a30fa601dc224879d0a461e9c15f8627003616c410a407586020974163817480bf4bfc3d28807082a063c15f832b079a1bf43d187d300ee11243ce85230fde188c03a828b050a006e254862704aa16c42c2801b00bd00fe296803f0b6653940cf82091a024e1c0f382490a39010e254941f00b2010c0e2804b0e32527494580630536076c2c2825480e30144005804d002e00a40388055097e00340168079889201dca0f8059253a4bfc01987a50f3a1e8426487ef103249cc01c83690022148414d80630f7a4a2c03c8417009501e614682bf00eb18dc1804071809a002c0288017005200b40f184cd283e016494e82bf25fe0a3401987a50f4243443f78819058e49cc18080390cb61034170804b0b2a01d41d7834b0a5e4544038862680eb12644b6857b0e66143c28a915102ba01c698f928c80df4b044ba82c70382041c0804035804a2b1c27b9185035600d4037406d8a5a0d2a015c4a3005613dc0cf80d513f22e5c082838b2955003e1cf819d06be0ae400780d527aa51bc162819d073e14d41688131296e0ae41b5841e804f1294a0f80268043507c010406ba83e099a012c5c709f643aa009c1a9085e008c05e8013004a01b202ec143017a495a029c27300ba08da024c4812701008615a92f52469006655a912b00f5002600c8005004200b4004805b0f0e00b40ff814d0002013c43781a300c601c40444009805200bc03c81c300921eac3d687970f0e1f2c3db80290002013c02980cd02fe539c5df824f09220022010c02103462bc4a3d80b900160b240168631009e21bc0d181ff00c601c40c6832b082a271403a89c280431e1c01084ab1432013c02d81c3005a07fc318806306564da400582c9082a0af403582eb084a4b544ed4075aa0a0fec049407189560cf435986b9173501ae1d581ff038627645b78a0880cf195c01c4019801a001c00c8005035e484c005941f00b22bfc032c65b00950006000808680c70004805405b80023b7a02cc00117190156000908080a30004816404f800239e2026c0012109012e0009086808f00045c3404180022e2a01cc001210500ce0009054805b00047cc40298002324200ec0011bdd0066000907f00023d1400080052106484c00086571fb1005629281cf01320004066816102ce)) (q (ReplayFast.packedGroup 2 0x5374a15845b08ba04344214007801e016c0098029005e0164a0f8005009e006c2618011001a006498a8006801f00340098011000a013c8958007011e003c031818f00520a64015803300a217e40484013803600543188005009e005c028801d002602f402e8033009200e42e68f9f0bde25f2009c059283e) (q (ReplayFast.packedGroup 1 0xc0004005801a000c0268005011e0022002c0130052006c003800b247e1eb43fe87970f56205c002804f0022155400682990066477401c93a900a2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31151 : (runProg 6 (evenMask 217) (s31151,get4 s31151 0) p31151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h36 h38 h44 h46 h56 h82 h85 h86 h104 h108 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31151 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R (R Z7698 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z778,Z5401,Z778,Z778⟩,⟨(R u91 Z1590 91),Z6738,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2658 56),(R (R Z7156 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3860,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z985,Z6040,Z985,Z985⟩,⟨Z1860,Z6846,Z1860,Z1860⟩,⟨(R u121 Z2932 121),(R (R (R Z7272 u44 44) u46 46) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z508,(R (R Z4332 u36 36) u86 86),Z508,Z508⟩,⟨(R Z1222 u8 8),(R (R Z6321 u44 44) u108 108),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2166 u108 108),(R (R Z6951 u82 82) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z3182 u46 46) u54 54),(R Z7399 u82 82),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z673,(R Z4819 u8 8),Z673,Z673⟩,⟨(R u91 Z1421 91),Z6588,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,Z7058,Z2433,Z2433⟩,⟨(R Z3316 u120 120),(R (R (R Z7515 u44 44) u82 82) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7734 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z811,(R Z5481 u86 86),Z811,Z811⟩,⟨Z1634,Z6760,Z1634,Z1634⟩,⟨(R Z2699 u120 120),Z7184,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z347 u69 69),(R Z3988 u8 8),(R (R Z7823 u44 44) u108 108),(R Z347 u69 69)⟩,⟨Z1032,Z6109,Z1032,Z1032⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z6865 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2954 57),Z7306,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4528,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6373 u44 44) u82 82) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R (R Z6994 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u118 Z3202 118),Z7434,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z705,Z4904,Z705,Z705⟩,⟨(R u85 Z1482 85),(R Z6621 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7080,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3375,(R (R Z7544 u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R (R Z7753 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z829,Z5851,Z829,Z829⟩,⟨Z1655,(R Z6785 u104 104),Z1655,Z1655⟩,⟨Z2821,(R (R Z7207 u82 82) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z402 u104 104),Z4072,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1109,Z6168,Z1109,Z1109⟩,⟨(R u37 Z1973 37),(R Z6893 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7346 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨(R u27 Z1366 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2367,(R (R (R Z7016 u44 44) u46 46) u108 108),Z2367,Z2367⟩,⟨Z3260,Z7457,Z3260,Z3260⟩⟩,⟨⟨Z724,(R Z5101 u86 86),Z724,Z724⟩,⟨Z1515,(R Z6659 u46 46),Z1515,Z1515⟩,⟨(R u118 Z2578 118),Z7114,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3433,Z7643,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3786,(R (R (R Z7776 u44 44) u46 46) u108 108),Z183⟩,⟨(R Z907 u2 2),Z5986,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1759,(R Z6821 u104 104),Z1759,Z1759⟩,⟨(R u56 Z2877 56),Z7244,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z460,Z4168,Z460,Z460⟩,⟨(R u85 Z1186 85),(R Z6272 u46 46),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2102 121),Z6931,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3101 u108 108),(R (R Z7371 u46 46) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z640,(R Z4767 u8 8),Z640,Z640⟩,⟨(R u91 Z1387 91),Z6520,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2395,Z7038,Z2395,Z2395⟩,⟨Z3280,(R Z7478 u46 46),Z3280,Z3280⟩⟩,⟨⟨Z758,(R Z5215 u86 86),Z758,Z758⟩,⟨Z1545,Z6715,Z1545,Z1545⟩,⟨Z2627,Z7136,Z2627,Z2627⟩,⟨Z3509,(R Z7665 u104 104),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3613,Z7703,(R (R u1 Z18 1) u2 2)⟩,⟨Z790,(R Z5420 u86 86),Z790,Z790⟩,⟨(R u91 Z1597 91),Z6743,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2671 u36 36),(R Z7161 u46 46),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3866,(R (R Z7803 u46 46) u104 104),(R (R Z296 u69 69) u86 86)⟩,⟨Z995,(R Z6072 u104 104),Z995,Z995⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6850 u46 46),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4368 u86 86),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1244,Z6336,Z1244,Z1244⟩,⟨Z2188,(R Z6958 u82 82),Z2188,Z2188⟩,⟨Z3187,(R (R (R Z7404 u44 44) u82 82) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z679,(R Z4847 u8 8),Z679,Z679⟩,⟨(R u91 Z1425 91),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R Z7062 u46 46),Z2444,Z2444⟩,⟨Z3326,(R (R Z7523 u82 82) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7739,(R u65 Z68 65)⟩,⟨Z817,(R Z5507 u86 86),Z817,Z817⟩,⟨Z1641,Z6768,Z1641,Z1641⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z7191,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4004 u8 8),(R (R Z7829 u44 44) u108 108),(R Z352 u69 69)⟩,⟨(R Z1036 u82 82),(R Z6116 u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u118 (R u101 Z1939 101) 118),(R Z6870 u46 46),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2974 121),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z566,(R Z4560 u36 36),Z566,Z566⟩,⟨Z1307,(R (R Z6379 u46 46) u82 82),Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z7000,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩,⟨⟨Z709,(R Z4965 u86 86),Z709,Z709⟩,⟨Z1496,(R Z6628 u104 104),Z1496,Z1496⟩,⟨(R u121 Z2516 121),(R Z7086 u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3382,(R (R (R Z7548 u44 44) u82 82) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R Z7758 u46 46),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5899 u82 82),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6789,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7213 u82 82),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,⟨Z1158,(R (R Z6205 u44 44) u108 108),Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z6899,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7353,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z608,(R Z4734 u8 8),Z608,Z608⟩,⟨(R u27 Z1374 27),Z6477,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2376,(R (R Z7021 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3265,(R Z7463 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z731,Z5124,Z731,Z731⟩,⟨Z1524,(R Z6669 u46 46),Z1524,Z1524⟩,⟨(R Z2591 u82 82),(R (R Z7121 u44 44) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3441,Z7647,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3794,(R (R Z7781 u44 44) u108 108),Z187⟩,⟨(R u27 Z941 27),(R Z5998 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z6825,Z1765,Z1765⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7250 u44 44) u108 108),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z472,(R Z4196 u86 86),Z472,Z472⟩,⟨Z1194,(R Z6294 u82 82),Z1194,Z1194⟩,⟨Z2126,Z6936,Z2126,Z2126⟩,⟨(R u57 Z3112 57),(R Z7376 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z647,(R Z4781 u8 8),Z647,Z647⟩,⟨(R u91 Z1391 91),(R (R Z6542 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,Z7043,Z2412,Z2412⟩,⟨Z3291,Z7484,Z3291,Z3291⟩⟩,⟨⟨Z764,(R Z5314 u86 86),Z764,Z764⟩,⟨(R Z1551 u86 86),Z6721,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2641,Z7140,Z2641,Z2641⟩,⟨Z3536,(R (R Z7671 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R (R Z7714 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z802 u8 8),(R Z5438 u86 86),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,Z6748,Z1614,Z1614⟩,⟨Z2683,Z7166,Z2683,Z2683⟩⟩,⟨⟨(R Z321 u8 8),Z3879,(R Z7808 u104 104),(R Z321 u8 8)⟩,⟨Z1003,Z6084,Z1003,Z1003⟩,⟨(R u37 Z1882 37),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2941 121),(R Z7282 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4432 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z6357 u82 82),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2209,Z6978,Z2209,Z2209⟩,⟨Z3194,(R Z7409 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z688,(R (R Z4866 u8 8) u36 36),Z688,Z688⟩,⟨(R u91 Z1429 91),(R (R Z6606 u46 46) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,Z7070,Z2464,Z2464⟩,⟨Z3341,(R (R Z7531 u82 82) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R Z7743 u104 104),(R u1 Z90 1)⟩,⟨Z821,(R Z5610 u36 36),Z821,Z821⟩,⟨Z1647,(R Z6773 u46 46),Z1647,Z1647⟩,⟨Z2806,(R Z7196 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z384,(R Z4020 u8 8),(R Z7836 u46 46),Z384⟩,⟨(R Z1041 u82 82),(R (R Z6141 u44 44) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1959 37),Z6876,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2978 121),Z7333,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z579,(R Z4580 u36 36),Z579,Z579⟩,⟨Z1345,(R Z6397 u82 82),Z1345,Z1345⟩,⟨(R u101 Z2316 101),Z7005,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3236,(R Z7447 u46 46),Z3236,Z3236⟩⟩,⟨⟨Z713,(R Z5078 u36 36),Z713,Z713⟩,⟨Z1504,(R (R Z6636 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2541,(R Z7093 u82 82),Z2541,Z2541⟩,⟨Z3390,(R (R Z7553 u46 46) u82 82),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7765,Z141⟩,⟨Z887,Z5954,Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6796 u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2858 u117 117),(R Z7230 u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z429,Z4136,Z429,Z429⟩,⟨(R u85 Z1176 85),(R Z6237 u82 82),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2009 u104 104),(R Z6911 u46 46),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z3074,Z7358,Z3074,Z3074⟩⟩,⟨⟨(R Z615 u108 108),(R Z4752 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),(R (R Z6505 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R Z7026 u46 46),Z2380,Z2380⟩,⟨Z3270,(R (R (R Z7468 u44 44) u46 46) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z742,Z5177,Z742,Z742⟩,⟨Z1529,Z6693,Z1529,Z1529⟩,⟨Z2613,Z7126,Z2613,Z2613⟩,⟨Z3470,(R (R Z7653 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z191,Z3828,(R Z7786 u46 46),Z191⟩,⟨(R u91 Z967 91),(R (R Z6004 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,(R Z6833 u46 46),Z1812,Z1812⟩,⟨(R u57 Z2918 57),(R Z7257 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z481 u2 2),Z4252,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u56 Z1205 56),Z6306,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2150,(R Z6940 u46 46),Z2150,Z2150⟩,⟨(R u121 Z3137 121),(R (R Z7381 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z660,(R Z4785 u8 8),Z660,Z660⟩,⟨(R u27 Z1397 27),Z6564,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R Z7047 u46 46),Z2420,Z2420⟩,⟨Z3302,(R Z7503 u82 82),Z3302,Z3302⟩⟩,⟨⟨Z770,(R Z5342 u36 36),Z770,Z770⟩,⟨(R u27 Z1566 27),(R Z6725 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,(R (R Z7146 u46 46) u104 104),Z2646,Z2646⟩,⟨Z3564,(R Z7676 u46 46),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7719 u46 46),(R u65 Z31 65)⟩,⟨Z806,(R Z5452 u86 86),Z806,Z806⟩,⟨Z1622,Z6753,Z1622,Z1622⟩,⟨Z2693,(R Z7174 u82 82),Z2693,Z2693⟩⟩,⟨⟨Z326,Z3885,(R (R (R Z7818 u44 44) u46 46) u108 108),Z326⟩,⟨Z1014,Z6101,Z1014,Z1014⟩,⟨(R u101 Z1891 101),(R Z6861 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2947 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4512,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6365 u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2219 u108 108),(R Z6986 u46 46),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u118 Z3198 118),(R (R Z7427 u44 44) u108 108),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z701,(R Z4886 u8 8),Z701,Z701⟩,⟨(R Z1469 u21 21),(R Z6610 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7075 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3357,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R (R (R Z7748 u44 44) u46 46) u108 108),(R u1 Z100 1)⟩,⟨Z825,(R Z5710 u36 36),Z825,Z825⟩,⟨Z1651,Z6778,Z1651,Z1651⟩,⟨(R u56 Z2811 56),Z7201,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z391,(R Z4040 u8 8),Z7845,Z391⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R Z6148 u46 46),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z1969 37),Z6886,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2982 121),(R Z7337 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4624,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1356,Z6460,Z1356,Z1356⟩,⟨Z2325,(R Z7011 u104 104),Z2325,Z2325⟩,⟨Z3247,Z7452,Z3247,Z3247⟩⟩,⟨⟨Z717,(R Z5088 u86 86),Z717,Z717⟩,⟨Z1511,(R (R Z6648 u44 44) u108 108),Z1511,Z1511⟩,⟨(R Z2563 u54 54),(R Z7110 u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3415,(R Z7566 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3776,(R Z7771 u104 104),(R (R Z165 u2 2) u36 36)⟩,⟨Z898,(R Z5973 u82 82),Z898,Z898⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6800 u46 46) u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2867 56),Z7236,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4152 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1181,(R Z6261 u104 104),Z1181,Z1181⟩,⟨(R u57 Z2076 57),Z6922,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3089,(R (R Z7363 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z619,(R (R Z4758 u8 8) u36 36),Z619,Z619⟩,⟨(R u91 Z1382 91),(R Z6509 u46 46),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2386,Z7032,Z2386,Z2386⟩,⟨(R u56 Z3275 56),(R (R Z7473 u44 44) u108 108),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z753,(R Z5208 u86 86),Z753,Z753⟩,⟨Z1536,Z6709,Z1536,Z1536⟩,⟨Z2620,(R Z7131 u46 46),Z2620,Z2620⟩,⟨Z3489,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3840,Z7792,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),Z6021,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,(R Z6840 u104 104),Z1817,Z1817⟩,⟨(R u57 Z2926 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z499,Z4304,Z499,Z499⟩,⟨Z1212,(R Z6317 u104 104),Z1212,Z1212⟩,⟨Z2162,Z6945,Z2162,Z2162⟩,⟨(R u121 Z3150 121),Z7388,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4792 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),(R Z6577 u46 46),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z7052,Z2429,Z2429⟩,⟨(R Z3311 u120 120),(R Z7507 u82 82),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z774,Z5372,Z774,Z774⟩,⟨(R u91 Z1580 91),Z6732,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,(R Z7151 u104 104),Z2651,Z2651⟩,⟨Z3574,(R (R Z7690 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3599,(R Z7699 u46 46),(R u1 Z10 1)⟩,⟨Z781,Z5402,Z781,Z781⟩,⟨(R u91 Z1591 91),(R Z6740 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2660 56),(R (R Z7157 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3861,(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R Z272 u2 2) u38 38)⟩,⟨Z989,Z6042,Z989,Z989⟩,⟨(R (R Z1865 u104 104) u108 108),Z6847,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z509,(R Z4336 u86 86),Z509,Z509⟩,⟨Z1232,(R Z6325 u46 46),Z1232,Z1232⟩,⟨(R Z2167 u108 108),(R (R (R Z6952 u44 44) u82 82) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z7400 u82 82),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z674,(R (R Z4828 u8 8) u36 36),Z674,Z674⟩,⟨(R u91 Z1422 91),Z6593,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z7059,Z2434,Z2434⟩,⟨Z3317,(R (R Z7516 u46 46) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7735 u46 46),(R u65 Z63 65)⟩,⟨Z812,(R Z5487 u86 86),Z812,Z812⟩,⟨Z1635,Z6762,Z1635,Z1635⟩,⟨(R u37 Z2712 37),Z7186,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z3992 u8 8) u86 86),(R (R Z7825 u44 44) u108 108),(R Z348 u69 69)⟩,⟨Z1033,Z6112,Z1033,Z1033⟩,⟨(R u101 Z1936 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2955 57),(R Z7308 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4544,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6376 u44 44) u82 82) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),(R Z6995 u46 46),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3203,Z7435,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4908,Z706,Z706⟩,⟨Z1483,(R Z6622 u104 104),Z1483,Z1483⟩,⟨(R u57 Z2490 57),Z7081,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3376,(R (R Z7545 u82 82) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7754 u46 46),(R u65 Z117 65)⟩,⟨Z830,Z5882,Z830,Z830⟩,⟨Z1656,(R (R Z6786 u44 44) u108 108),Z1656,Z1656⟩,⟨Z2824,(R (R (R Z7208 u44 44) u82 82) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R Z403 u104 104),Z4080,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1112,Z6176,Z1112,Z1112⟩,⟨(R u37 Z1974 37),(R (R Z6894 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7347 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z602,Z4684,Z602,Z602⟩,⟨(R u27 Z1368 27),(R Z6469 u46 46),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2368,(R (R Z7017 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3262,Z7460,Z3262,Z3262⟩⟩,⟨⟨Z726,Z5102,Z726,Z726⟩,⟨Z1517,(R Z6660 u46 46),Z1517,Z1517⟩,⟨(R u118 Z2579 118),Z7116,(R u118 Z2579 118),(R u118 Z2579 118)⟩,⟨Z3436,(R Z7644 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3787,(R (R Z7777 u44 44) u108 108),Z184⟩,⟨(R Z908 u2 2),Z5988,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1760,(R (R Z6822 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u56 Z2878 56),Z7246,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z463,Z4172,Z463,Z463⟩,⟨(R u85 Z1188 85),Z6276,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),(R Z6932 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3102 u108 108),(R Z7372 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z642,(R (R Z4769 u8 8) u86 86),Z642,Z642⟩,⟨(R u91 Z1388 91),Z6525,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z7039 u82 82),Z2401,Z2401⟩,⟨(R u56 Z3281 56),Z7479,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z759,(R Z5221 u86 86),Z759,Z759⟩,⟨(R Z1547 u86 86),Z6716,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2630,(R Z7137 u104 104),Z2630,Z2630⟩,⟨Z3512,(R (R (R Z7667 u44 44) u46 46) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R (R Z7705 u44 44) u104 104) u108 108),(R u65 Z19 65)⟩,⟨Z796,(R Z5431 u86 86),Z796,Z796⟩,⟨(R u91 Z1598 91),Z6744,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2676,(R Z7162 u46 46),Z2676,Z2676⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3868,(R (R Z7804 u46 46) u104 104),(R (R Z297 u69 69) u86 86)⟩,⟨Z1000,(R (R Z6075 u44 44) u108 108),Z1000,Z1000⟩,⟨(R (R Z1870 u104 104) u108 108),Z6851,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2938 121),(R Z7278 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4384 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u86 86),Z6341,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2193 u44 44),Z6973,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3188,(R (R Z7405 u46 46) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z682,(R (R Z4849 u8 8) u36 36),Z682,Z682⟩,⟨(R u91 Z1426 91),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,Z7064,Z2445,Z2445⟩,⟨Z3327,(R (R (R Z7524 u44 44) u82 82) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7740,(R u65 Z70 65)⟩,⟨Z818,(R Z5508 u86 86),Z818,Z818⟩,⟨Z1642,Z6770,Z1642,Z1642⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),Z7192,(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨Z380,(R Z4008 u8 8),(R (R Z7832 u44 44) u108 108),Z380⟩,⟨(R Z1037 u82 82),Z6125,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1940 101),(R Z6872 u46 46),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2975 121),(R (R Z7314 u46 46) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z570,(R Z4564 u36 36),Z570,Z570⟩,⟨Z1324,(R (R Z6380 u46 46) u82 82),Z1324,Z1324⟩,⟨(R u101 Z2310 101),(R Z7001 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3219,Z7442,Z3219,Z3219⟩⟩,⟨⟨Z710,Z5041,Z710,Z710⟩,⟨Z1500,(R (R (R Z6629 u44 44) u46 46) u108 108),Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R (R Z7087 u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3384,(R (R (R Z7550 u44 44) u82 82) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3752,Z7759,(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5922 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6791,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7214 u82 82),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1169 u21 21),(R Z6209 u46 46),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1998 101),Z6900,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7354 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z612,(R Z4740 u8 8),Z612,Z612⟩,⟨(R u27 Z1375 27),Z6480,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2377,(R Z7022 u46 46),Z2377,Z2377⟩,⟨(R u56 Z3266 56),(R Z7464 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z733,Z5125,Z733,Z733⟩,⟨Z1525,Z6676,Z1525,Z1525⟩,⟨Z2594,(R Z7122 u46 46),Z2594,Z2594⟩,⟨Z3443,Z7648,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z188,Z3799,(R Z7782 u46 46),Z188⟩,⟨(R u27 Z945 27),(R Z6000 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1787 u36 36),Z6827,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2915 57),(R Z7251 u46 46),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z475,(R Z4216 u36 36),Z475,Z475⟩,⟨Z1199,(R Z6296 u82 82),Z1199,Z1199⟩,⟨Z2137,Z6937,Z2137,Z2137⟩,⟨(R u57 Z3116 57),(R (R (R Z7377 u44 44) u46 46) u108 108),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z648,(R Z4782 u8 8),Z648,Z648⟩,⟨(R u91 Z1392 91),(R (R Z6544 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z7044,Z2414,Z2414⟩,⟨Z3293,Z7485,Z3293,Z3293⟩⟩,⟨⟨Z765,(R (R Z5317 u36 36) u86 86),Z765,Z765⟩,⟨(R Z1552 u86 86),Z6722,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2642,Z7141,Z2642,Z2642⟩,⟨Z3539,(R (R Z7672 u44 44) u108 108),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7716 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z803 u8 8),(R Z5441 u86 86),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1615,Z6749,Z1615,Z1615⟩,⟨Z2687,Z7168,Z2687,Z2687⟩⟩,⟨⟨(R Z322 u8 8),Z3880,(R Z7810 u104 104),(R Z322 u8 8)⟩,⟨Z1005,Z6088,Z1005,Z1005⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6857 u46 46) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2942 121),Z7285,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4436,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1252 u120 120),(R Z6358 u82 82),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2211,Z6980,Z2211,Z2211⟩,⟨(R u118 Z3195 118),(R Z7410 u82 82),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z698,(R Z4876 u8 8),Z698,Z698⟩,⟨(R u91 Z1430 91),(R (R Z6607 u46 46) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z7071,Z2465,Z2465⟩,⟨Z3351,(R (R (R Z7532 u44 44) u82 82) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R Z7744 u104 104),(R u1 Z91 1)⟩,⟨Z822,(R Z5612 u36 36),Z822,Z822⟩,⟨Z1648,Z6774,Z1648,Z1648⟩,⟨(R u56 Z2807 56),Z7197,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z385,(R Z4024 u8 8),(R Z7838 u46 46),Z385⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z6144 u44 44) u108 108),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1960 37),Z6877,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2979 121),Z7334,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z582,(R Z4584 u36 36),Z582,Z582⟩,⟨Z1352,(R Z6398 u82 82),Z1352,Z1352⟩,⟨(R u101 Z2317 101),Z7008,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3240,Z7448,Z3240,Z3240⟩⟩,⟨⟨Z714,Z5082,Z714,Z714⟩,⟨Z1505,(R (R Z6639 u44 44) u108 108),Z1505,Z1505⟩,⟨Z2551,(R Z7094 u82 82),Z2551,Z2551⟩,⟨Z3405,(R (R Z7555 u46 46) u82 82),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3761,Z7768,(R (R Z162 u2 2) u8 8)⟩,⟨Z890,Z5956,Z890,Z890⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6797 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2864 56),(R (R Z7231 u44 44) u108 108),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1177 85),Z6249,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6912,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z3075 u44 44),Z7360,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4753 u8 8) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z7027,Z2381,Z2381⟩,⟨Z3271,(R (R Z7469 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z744,Z5178,Z744,Z744⟩,⟨Z1530,Z6694,Z1530,Z1530⟩,⟨Z2615,Z7128,Z2615,Z2615⟩,⟨Z3472,(R Z7654 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z192,Z3829,Z7787,Z192⟩,⟨(R u91 Z970 91),(R Z6005 u46 46),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,Z6834,Z1813,Z1813⟩,⟨(R u57 Z2920 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z484 u2 2),(R Z4276 u36 36),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1206,Z6308,Z1206,Z1206⟩,⟨Z2152,Z6941,Z2152,Z2152⟩,⟨(R u121 Z3138 121),(R Z7383 u46 46),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4786 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z6568,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z7048,Z2421,Z2421⟩,⟨Z3303,(R (R Z7504 u82 82) u104 104),Z3303,Z3303⟩⟩,⟨⟨Z771,Z5356,Z771,Z771⟩,⟨(R u27 Z1570 27),Z6726,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,(R Z7147 u104 104),Z2647,Z2647⟩,⟨Z3568,Z7678,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7721 u46 46),(R u65 Z32 65)⟩,⟨Z808,(R Z5453 u86 86),Z808,Z808⟩,⟨Z1626,(R Z6756 u104 104),Z1626,Z1626⟩,⟨(R Z2695 u120 120),(R Z7180 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z331,(R Z3976 u8 8),(R (R (R Z7819 u44 44) u46 46) u108 108),Z331⟩,⟨Z1021,Z6102,Z1021,Z1021⟩,⟨(R u101 Z1894 101),(R Z6862 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2948 57),(R Z7301 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4516 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6369 u82 82) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2220 u108 108),Z6988,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u118 Z3199 118),(R Z7428 u46 46),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z702,(R Z4888 u8 8),Z702,Z702⟩,⟨(R u85 Z1475 85),(R Z6613 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7076 u46 46),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3359,(R (R (R Z7540 u46 46) u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R (R Z7749 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z826,Z5737,Z826,Z826⟩,⟨Z1652,(R Z6779 u82 82),Z1652,Z1652⟩,⟨(R u56 Z2813 56),(R Z7203 u82 82),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z393,(R Z4044 u8 8),Z7848,Z393⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6156,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1970 37),(R Z6887 u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2999,Z7338,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u44 44),Z4648,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1357 u82 82),(R Z6461 u104 104),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2359,(R Z7012 u104 104),Z2359,Z2359⟩,⟨Z3257,(R Z7453 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z720,(R Z5089 u86 86),Z720,Z720⟩,⟨Z1512,(R (R Z6650 u44 44) u108 108),Z1512,Z1512⟩,⟨(R u118 Z2568 118),(R (R Z7111 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3417,Z7633,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3778,(R Z7772 u104 104),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z901,(R Z5974 u82 82),Z901,Z901⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z6804 u82 82),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2868 56),Z7239,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,(R Z6263 u104 104),Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R Z6926 u46 46),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3096,(R Z7364 u46 46),Z3096,Z3096⟩⟩,⟨⟨Z621,(R Z4761 u8 8),Z621,Z621⟩,⟨(R u91 Z1383 91),(R Z6512 u46 46),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z7033,Z2388,Z2388⟩,⟨Z3276,(R Z7474 u46 46),Z3276,Z3276⟩⟩,⟨⟨Z754,(R Z5209 u86 86),Z754,Z754⟩,⟨Z1538,Z6712,Z1538,Z1538⟩,⟨Z2621,Z7132,Z2621,Z2621⟩,⟨Z3491,(R (R Z7661 u46 46) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,Z7793,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),Z6026,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,(R (R Z6841 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u57 Z2929 57),(R (R Z7266 u46 46) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z501,(R Z4320 u86 86),Z501,Z501⟩,⟨(R u56 Z1214 56),(R Z6318 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2163,(R Z6947 u82 82),Z2163,Z2163⟩,⟨(R Z3155 u117 117),Z7390,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4800 u8 8) u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1402 27),(R Z6580 u46 46),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,(R Z7054 u82 82),Z2430,Z2430⟩,⟨(R Z3312 u120 120),(R Z7510 u82 82),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z775,(R Z5377 u36 36),Z775,Z775⟩,⟨(R u91 Z1584 91),Z6733,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2652 56),(R (R (R Z7152 u44 44) u46 46) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3575,(R Z7691 u46 46),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3602,Z7700,(R u1 Z15 1)⟩,⟨Z783,Z5415,Z783,Z783⟩,⟨(R u91 Z1592 91),(R (R Z6741 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R Z7158 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3863,(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R Z294 u69 69) u86 86)⟩,⟨Z990,Z6044,Z990,Z990⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6848 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z510,(R Z4340 u86 86),Z510,Z510⟩,⟨Z1233,(R Z6328 u46 46),Z1233,Z1233⟩,⟨(R Z2169 u108 108),(R Z6954 u82 82),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R (R Z3184 u46 46) u54 54),(R Z7401 u82 82),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z676,(R Z4842 u8 8),Z676,Z676⟩,⟨(R u91 Z1423 91),Z6596,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R Z7060 u104 104),Z2435,Z2435⟩,⟨Z3319,(R Z7518 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,Z7736,(R u65 Z65 65)⟩,⟨Z814,(R Z5491 u86 86),Z814,Z814⟩,⟨Z1636,Z6763,Z1636,Z1636⟩,⟨(R u37 Z2714 37),(R Z7188 u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z349 u69 69),(R Z3996 u8 8),(R (R Z7826 u44 44) u108 108),(R Z349 u69 69)⟩,⟨Z1034,(R Z6113 u82 82),Z1034,Z1034⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z6868 u44 44) u108 108),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u57 Z2956 57),(R Z7309 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6377 u46 46) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6996,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u118 Z3204 118),(R (R Z7437 u44 44) u108 108),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z707,(R Z4937 u86 86),Z707,Z707⟩,⟨(R u85 Z1487 85),(R Z6625 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2497 57),(R Z7083 u82 82),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3378,(R (R (R (R Z7546 u44 44) u46 46) u82 82) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R Z7755 u46 46),(R u65 Z118 65)⟩,⟨(R u1 Z833 1),Z5894,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1657,(R Z6787 u46 46),Z1657,Z1657⟩,⟨Z2850,(R (R Z7209 u46 46) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R Z404 u104 104),(R Z4084 u36 36),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1117 u21 21) u54 54),Z6189,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u101 Z1995 101),Z6896,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7349,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z603,Z4700,Z603,Z603⟩,⟨(R u27 Z1369 27),(R Z6472 u46 46),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2371,(R (R Z7018 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3263,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z728,Z5116,Z728,Z728⟩,⟨Z1521,(R Z6665 u46 46),Z1521,Z1521⟩,⟨Z2581,Z7118,Z2581,Z2581⟩,⟨Z3437,(R (R Z7645 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3789,(R (R Z7778 u44 44) u108 108),Z185⟩,⟨(R Z909 u2 2),Z5992,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1761,(R Z6823 u46 46),Z1761,Z1761⟩,⟨(R u56 Z2879 56),Z7248,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z466,Z4180,Z466,Z466⟩,⟨(R u85 Z1190 85),Z6277,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,Z6934,Z2112,Z2112⟩,⟨Z3105,(R Z7373 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z643,(R Z4776 u8 8),Z643,Z643⟩,⟨(R u91 Z1389 91),Z6528,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,Z7041,Z2403,Z2403⟩,⟨(R u56 Z3282 56),Z7481,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z760,Z5261,Z760,Z760⟩,⟨Z1549,Z6719,Z1549,Z1549⟩,⟨Z2632,(R (R Z7138 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3528,(R (R Z7668 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R (R Z7712 u44 44) u46 46) u108 108),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),(R Z5432 u86 86),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z6746,Z1606,Z1606⟩,⟨Z2677,Z7163,Z2677,Z2677⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3874,(R (R Z7806 u46 46) u104 104),(R (R Z298 u69 69) u86 86)⟩,⟨Z1001,(R (R Z6076 u44 44) u108 108),Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z6854,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2939 121),(R Z7279 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4424,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6344,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2194 u44 44),(R Z6974 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u118 Z3192 118),(R Z7406 u82 82),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z683,(R Z4852 u8 8),Z683,Z683⟩,⟨(R u91 Z1427 91),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z7066,Z2455,Z2455⟩,⟨Z3337,(R (R Z7525 u46 46) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R (R (R Z7741 u44 44) u104 104) u108 108),Z88⟩,⟨Z819,Z5571,Z819,Z819⟩,⟨Z1643,(R Z6771 u104 104),Z1643,Z1643⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R Z7194 u104 104),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨Z381,(R (R Z4012 u8 8) u36 36),(R Z7833 u46 46),Z381⟩,⟨(R Z1038 u82 82),Z6126,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u118 (R u101 Z1941 101) 118),(R Z6873 u46 46),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2976 121),(R Z7315 u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z576,(R Z4568 u36 36),Z576,Z576⟩,⟨Z1329,(R Z6385 u82 82),Z1329,Z1329⟩,⟨(R u101 Z2311 101),(R (R Z7002 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3233,(R Z7445 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z711,Z5072,Z711,Z711⟩,⟨Z1501,(R (R (R Z6632 u44 44) u46 46) u108 108),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3385,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7761,(R u65 Z129 65)⟩,⟨Z884,(R (R Z5926 u44 44) u108 108),Z884,Z884⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6792,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7228,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4128,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1170 u21 21),Z6228,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R Z6909 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3052,(R (R Z7355 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4741 u8 8) u36 36),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1376 27),Z6488,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2378,(R Z7023 u46 46),Z2378,Z2378⟩,⟨Z3268,(R Z7466 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z734,Z5126,Z734,Z734⟩,⟨Z1526,Z6684,Z1526,Z1526⟩,⟨Z2600,Z7123,Z2600,Z2600⟩,⟨Z3446,Z7650,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z189,Z3800,(R Z7783 u46 46),Z189⟩,⟨(R u27 Z954 27),(R (R Z6001 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),Z6829,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2916 57),Z7255,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨Z1201,Z6304,Z1201,Z1201⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z6938 u104 104),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z3118 57),(R (R Z7378 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z654,(R Z4783 u8 8),Z654,Z654⟩,⟨(R u91 Z1393 91),(R Z6548 u46 46),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R Z7045 u104 104),Z2415,Z2415⟩,⟨Z3294,Z7488,Z3294,Z3294⟩⟩,⟨⟨Z766,(R Z5320 u86 86),Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z6723 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z7144,Z2644,Z2644⟩,⟨Z3540,(R Z7673 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7717 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z804,(R Z5442 u86 86),Z804,Z804⟩,⟨Z1620,(R Z6750 u82 82),Z1620,Z1620⟩,⟨Z2688,Z7169,Z2688,Z2688⟩⟩,⟨⟨(R Z323 u8 8),Z3881,(R Z7811 u104 104),(R Z323 u8 8)⟩,⟨Z1008,Z6096,Z1008,Z1008⟩,⟨(R u101 Z1889 101),(R Z6858 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2943 121),Z7286,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z534,Z4472,Z534,Z534⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z6359 u82 82),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2214,Z6982,Z2214,Z2214⟩,⟨Z3196,Z7424,Z3196,Z3196⟩⟩,⟨⟨Z699,(R Z4882 u8 8),Z699,Z699⟩,⟨Z1447,(R (R Z6608 u46 46) u104 104),Z1447,Z1447⟩,⟨Z2471,Z7072,Z2471,Z2471⟩,⟨Z3352,(R (R Z7533 u46 46) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R Z7746 u104 104),(R u1 Z92 1)⟩,⟨Z823,Z5637,Z823,Z823⟩,⟨Z1649,Z6775,Z1649,Z1649⟩,⟨(R u56 Z2808 56),Z7198,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z387,(R Z4028 u8 8),(R Z7839 u46 46),Z387⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R Z6145 u46 46),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z1961 37),Z6880,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2980 121),(R Z7335 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z586,(R Z4588 u36 36),Z586,Z586⟩,⟨(R Z1354 u82 82),(R Z6400 u82 82),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u101 Z2320 101),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3245,Z7449,Z3245,Z3245⟩⟩,⟨⟨Z715,Z5083,Z715,Z715⟩,⟨Z1507,(R (R Z6640 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2557,Z7108,Z2557,Z2557⟩,⟨Z3410,(R (R Z7556 u46 46) u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3763,(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z894,Z5969,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6798 u82 82) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2865 56),(R Z7232 u46 46),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1178 85),Z6250,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2067 57),Z6915,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3076 u44 44),Z7361,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4754 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z6507 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z7029,Z2382,Z2382⟩,⟨(R u56 Z3272 56),(R (R Z7470 u44 44) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z751,Z5180,Z751,Z751⟩,⟨Z1532,Z6696,Z1532,Z1532⟩,⟨Z2616,(R Z7129 u104 104),Z2616,Z2616⟩,⟨Z3475,Z7655,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z193,Z3830,Z7789,Z193⟩,⟨(R u91 Z971 91),(R Z6006 u46 46),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z6835,Z1814,Z1814⟩,⟨(R u57 Z2921 57),(R Z7259 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z485 u2 2),Z4292,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u56 Z1208 56),Z6312,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2160,Z6942,Z2160,Z2160⟩,⟨(R u121 Z3143 121),(R Z7386 u46 46),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4788 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),(R Z6571 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,Z7049,Z2424,Z2424⟩,⟨Z3306,(R (R (R Z7505 u44 44) u82 82) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z772,Z5366,Z772,Z772⟩,⟨(R u27 Z1571 27),Z6729,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2648 56),(R Z7148 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3569,Z7680,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3639,Z7728,(R u65 Z33 65)⟩,⟨Z809,(R Z5462 u86 86),Z809,Z809⟩,⟨Z1628,(R (R Z6757 u44 44) u108 108),Z1628,Z1628⟩,⟨(R Z2696 u120 120),(R (R Z7181 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z334,(R Z3980 u8 8),(R (R (R Z7821 u44 44) u46 46) u108 108),Z334⟩,⟨Z1022,Z6104,Z1022,Z1022⟩,⟨(R u101 Z1895 101),(R (R (R Z6863 u44 44) u46 46) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2949 57),Z7303,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4520,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6371 u82 82) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2221 u108 108),Z6990,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3200,Z7430,Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4893 u8 8),Z703,Z703⟩,⟨Z1476,(R Z6614 u104 104),Z1476,Z1476⟩,⟨(R Z2485 u104 104),Z7077,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3372,(R (R Z7541 u82 82) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R (R Z7750 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z827,(R Z5780 u36 36),Z827,Z827⟩,⟨Z1653,Z6781,Z1653,Z1653⟩,⟨(R u56 Z2815 56),(R Z7204 u82 82),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z396,(R Z4048 u8 8),Z7851,Z396⟩,⟨Z1106,Z6164,Z1106,Z1106⟩,⟨(R u37 Z1971 37),Z6889,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7341,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z592,Z4664,Z592,Z592⟩,⟨(R Z1358 u82 82),(R Z6464 u104 104),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2361,(R Z7014 u104 104),Z2361,Z2361⟩,⟨Z3258,(R (R Z7454 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z721,(R (R Z5092 u36 36) u86 86),Z721,Z721⟩,⟨Z1513,(R (R Z6652 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2570,(R Z7112 u46 46),Z2570,Z2570⟩,⟨Z3425,Z7634,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z175,Z3780,(R Z7774 u104 104),Z175⟩,⟨(R Z904 u2 2),(R Z5976 u82 82),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z6805 u82 82),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2869 56),(R (R Z7241 u44 44) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,⟨Z1183,(R (R Z6265 u44 44) u108 108),Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z6928,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3099 u108 108),Z7365,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z625,(R Z4765 u8 8),Z625,Z625⟩,⟨(R u91 Z1384 91),Z6517,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,Z7036,Z2389,Z2389⟩,⟨Z3277,(R Z7475 u46 46),Z3277,Z3277⟩⟩,⟨⟨Z755,(R Z5211 u86 86),Z755,Z755⟩,⟨Z1539,Z6713,Z1539,Z1539⟩,⟨Z2623,Z7133,Z2623,Z2623⟩,⟨Z3495,(R Z7662 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3858,Z7796,Z247⟩,⟨(R u91 Z980 91),Z6028,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R Z6842 u46 46),Z1848,Z1848⟩,⟨(R u121 Z2930 121),(R Z7270 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z506,(R Z4324 u86 86),Z506,Z506⟩,⟨(R u56 Z1216 56),(R Z6319 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2164 u108 108),(R Z6948 u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3158,Z7393,Z3158,Z3158⟩⟩,⟨⟨Z671,(R (R Z4808 u8 8) u86 86),Z671,Z671⟩,⟨(R u27 Z1403 27),Z6581,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2431,Z7056,Z2431,Z2431⟩,⟨(R Z3314 u120 120),(R Z7512 u82 82),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z776,(R Z5379 u36 36),Z776,Z776⟩,⟨(R u91 Z1585 91),Z6736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2654 56),(R (R Z7153 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3577,Z7693,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3603,Z7701,(R u1 Z16 1)⟩,⟨Z784,Z5417,Z784,Z784⟩,⟨(R u91 Z1596 91),(R Z6742 u46 46),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2665 56),(R Z7159 u46 46),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3864,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z295 u69 69)⟩,⟨Z992,(R Z6070 u104 104),Z992,Z992⟩,⟨(R Z1867 u104 104),(R (R Z6849 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2936 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z511,(R Z4360 u86 86),Z511,Z511⟩,⟨Z1235,Z6333,Z1235,Z1235⟩,⟨Z2170,(R Z6957 u82 82),Z2170,Z2170⟩,⟨(R u118 Z3186 118),(R (R Z7403 u82 82) u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z677,(R Z4846 u8 8),Z677,Z677⟩,⟨(R u91 Z1424 91),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R (R Z7061 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3321,(R Z7522 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7737,(R u65 Z66 65)⟩,⟨Z815,(R Z5493 u86 86),Z815,Z815⟩,⟨Z1640,Z6767,Z1640,Z1640⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7190,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4000 u8 8),(R (R Z7828 u44 44) u108 108),(R Z350 u69 69)⟩,⟨Z1035,(R Z6114 u82 82),Z1035,Z1035⟩,⟨(R u101 Z1938 101),(R Z6869 u46 46),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2973 121),(R (R Z7312 u82 82) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z565,(R Z4556 u36 36),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6378 u46 46) u82 82),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z6999,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3207,(R Z7438 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z708,Z4945,Z708,Z708⟩,⟨(R u85 Z1493 85),(R Z6626 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2511,(R Z7085 u82 82),Z2511,Z2511⟩,⟨Z3380,(R (R (R Z7547 u44 44) u82 82) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R Z7757 u46 46),(R u65 Z125 65)⟩,⟨(R u1 Z840 1),(R Z5898 u82 82),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1658,Z6788,Z1658,Z1658⟩,⟨Z2852,(R Z7211 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R Z405 u104 104),Z4088,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1148,(R Z6204 u104 104),Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z6897,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7351,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z605,Z4728,Z605,Z605⟩,⟨(R u27 Z1371 27),Z6476,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2374,(R (R Z7020 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3264,(R (R Z7462 u46 46) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z729,Z5121,Z729,Z729⟩,⟨Z1523,(R Z6668 u46 46),Z1523,Z1523⟩,⟨(R u118 Z2584 118),Z7119,(R u118 Z2584 118),(R u118 Z2584 118)⟩,⟨Z3439,(R Z7646 u46 46),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3791,(R (R Z7780 u44 44) u108 108),Z186⟩,⟨(R u27 Z938 27),Z5993,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1763,Z6824,Z1763,Z1763⟩,⟨(R u56 (R Z2880 u54 54) 56),(R Z7249 u104 104),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨Z471,Z4188,Z471,Z471⟩,⟨Z1193,(R Z6293 u82 82),Z1193,Z1193⟩,⟨Z2117,Z6935,Z2117,Z2117⟩,⟨(R u57 Z3106 57),(R Z7375 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z644,(R Z4777 u8 8),Z644,Z644⟩,⟨(R u91 Z1390 91),(R Z6540 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z7042,Z2406,Z2406⟩,⟨(R u56 Z3284 56),Z7482,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z761,Z5297,Z761,Z761⟩,⟨(R Z1550 u86 86),Z6720,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2639,(R Z7139 u46 46),Z2639,Z2639⟩,⟨Z3530,(R (R Z7669 u44 44) u108 108),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R Z7713 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),(R (R Z5433 u36 36) u86 86),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1608,Z6747,Z1608,Z1608⟩,⟨Z2681,Z7165,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3875,(R (R Z7807 u46 46) u104 104),Z300⟩,⟨Z1002,(R Z6080 u46 46),Z1002,Z1002⟩,⟨(R u37 Z1881 37),Z6855,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2940 121),(R Z7281 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4428,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z6353 u82 82),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2207,(R (R Z6975 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u118 Z3193 118),(R Z7407 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z685,(R (R Z4861 u8 8) u36 36),Z685,Z685⟩,⟨(R u91 Z1428 91),(R (R Z6605 u46 46) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7068 u82 82),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3339,(R Z7530 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R (R Z7742 u46 46) u104 104),(R u1 Z89 1)⟩,⟨Z820,Z5607,Z820,Z820⟩,⟨Z1646,(R (R Z6772 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),(R (R Z7195 u44 44) u108 108),(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩⟩,⟨⟨Z382,(R Z4016 u8 8),(R Z7835 u46 46),Z382⟩,⟨(R Z1039 u82 82),Z6128,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1958,Z6874,Z1958,Z1958⟩,⟨(R u121 Z2977 121),(R Z7318 u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z577,(R Z4572 u36 36),Z577,Z577⟩,⟨Z1330,(R Z6393 u82 82),Z1330,Z1330⟩,⟨(R u101 Z2313 101),(R Z7003 u46 46),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3234,(R (R Z7446 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z712,Z5075,Z712,Z712⟩,⟨Z1502,(R (R Z6633 u44 44) u108 108),Z1502,Z1502⟩,⟨(R Z2537 u117 117),(R (R Z7089 u46 46) u82 82),(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3386,(R (R Z7552 u46 46) u82 82),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3757,Z7764,(R u65 Z130 65)⟩,⟨Z885,(R Z5930 u46 46),Z885,Z885⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6794 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7229,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4132 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1175 85),Z6233,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z3073 u44 44),(R Z7356 u46 46),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4751 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z6497,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,(R Z7025 u46 46),Z2379,Z2379⟩,⟨(R u56 Z3269 56),(R Z7467 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z739,Z5147,Z739,Z739⟩,⟨Z1527,Z6688,Z1527,Z1527⟩,⟨Z2606,Z7124,Z2606,Z2606⟩,⟨Z3469,(R Z7652 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z190,Z3823,(R Z7785 u46 46),Z190⟩,⟨(R u91 Z964 91),(R (R Z6003 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,(R (R Z6832 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u57 Z2917 57),Z7256,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z480 u2 2),Z4228,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1202,Z6305,Z1202,Z1202⟩,⟨Z2148,(R (R Z6939 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z3132 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z656,(R (R Z4784 u8 8) u86 86),Z656,Z656⟩,⟨(R u27 Z1395 27),Z6562,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R (R Z7046 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3300,(R Z7502 u82 82),Z3300,Z3300⟩⟩,⟨⟨Z768,(R Z5330 u36 36),Z768,Z768⟩,⟨(R u27 Z1560 27),(R (R Z6724 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2645,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2645,Z2645⟩,⟨Z3550,(R Z7674 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7718 u46 46),(R u65 Z27 65)⟩,⟨Z805,(R Z5443 u86 86),Z805,Z805⟩,⟨Z1621,Z6752,Z1621,Z1621⟩,⟨Z2689,Z7172,Z2689,Z2689⟩⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z7817 u104 104),(R Z324 u8 8)⟩,⟨Z1011,Z6100,Z1011,Z1011⟩,⟨(R u101 Z1890 101),(R Z6859 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2945 121),Z7288,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4476 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1254,(R Z6360 u82 82),Z1254,Z1254⟩,⟨(R Z2217 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3197,(R Z7426 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z700,(R Z4884 u8 8),Z700,Z700⟩,⟨Z1457,(R Z6609 u104 104),Z1457,Z1457⟩,⟨Z2477,(R Z7074 u104 104),Z2477,Z2477⟩,⟨Z3353,(R Z7538 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R Z7747 u104 104),(R u1 Z99 1)⟩,⟨Z824,Z5692,Z824,Z824⟩,⟨Z1650,Z6777,Z1650,Z1650⟩,⟨(R u56 Z2810 56),Z7200,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z390,(R Z4032 u8 8),Z7844,Z390⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R Z6146 u46 46),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z1962 37),Z6883,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2981 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4596,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1355 u82 82),Z6457,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2322 101),(R (R Z7010 u46 46) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3246,Z7451,Z3246,Z3246⟩⟩,⟨⟨Z716,Z5085,Z716,Z716⟩,⟨Z1509,(R (R Z6645 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2561,Z7109,Z2561,Z2561⟩,⟨Z3413,(R Z7560 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3774,(R (R Z7770 u46 46) u104 104),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z896,Z5972,Z896,Z896⟩,⟨Z1712,(R (R (R Z6799 u44 44) u82 82) u108 108),Z1712,Z1712⟩,⟨(R u56 Z2866 56),Z7233,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1180,Z6252,Z1180,Z1180⟩,⟨(R u57 Z2074 57),(R Z6918 u82 82),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z3077 u44 44),(R Z7362 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z618,(R Z4757 u8 8),Z618,Z618⟩,⟨(R u91 Z1381 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2383,Z7030,Z2383,Z2383⟩,⟨(R u56 Z3273 56),(R (R Z7472 u44 44) u108 108),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z752,Z5184,Z752,Z752⟩,⟨Z1533,Z6697,Z1533,Z1533⟩,⟨Z2619,(R (R Z7130 u44 44) u108 108),Z2619,Z2619⟩,⟨Z3488,Z7656,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3835,Z7790,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),(R Z6008 u46 46),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,Z6837,Z1815,Z1815⟩,⟨(R u57 Z2925 57),Z7264,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z488,Z4296,Z488,Z488⟩,⟨(R u56 Z1210 56),Z6316,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2161,Z6944,Z2161,Z2161⟩,⟨(R u121 Z3144 121),(R Z7387 u46 46),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4789 u8 8) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z6576 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z7051,Z2427,Z2427⟩,⟨Z3309,(R (R Z7506 u46 46) u82 82),Z3309,Z3309⟩⟩,⟨⟨Z773,Z5370,Z773,Z773⟩,⟨(R u27 Z1572 27),Z6730,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,(R Z7150 u104 104),Z2649,Z2649⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R Z7733 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z810,(R Z5463 u86 86),Z810,Z810⟩,⟨Z1632,(R Z6758 u46 46),Z1632,Z1632⟩,⟨(R Z2698 u120 120),(R Z7182 u46 46),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z335,(R Z3984 u8 8),(R (R (R Z7822 u44 44) u46 46) u108 108),Z335⟩,⟨Z1025,Z6105,Z1025,Z1025⟩,⟨(R u101 Z1898 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7305,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6372 u82 82) u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R Z6993 u104 104),Z2222,Z2222⟩,⟨(R u118 Z3201 118),Z7432,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z704,(R Z4902 u8 8),Z704,Z704⟩,⟨(R u85 Z1481 85),(R Z6616 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7078,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3373,(R (R Z7542 u82 82) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R (R Z7752 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z828,Z5846,Z828,Z828⟩,⟨Z1654,Z6782,Z1654,Z1654⟩,⟨Z2819,(R Z7205 u82 82),Z2819,Z2819⟩⟩,⟨⟨(R Z401 u104 104),Z4052,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1107,Z6166,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6891,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7343,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z593,Z4672,Z593,Z593⟩,⟨(R u27 Z1362 27),(R (R Z6465 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2365,(R Z7015 u104 104),Z2365,Z2365⟩,⟨Z3259,(R Z7455 u46 46),Z3259,Z3259⟩⟩,⟨⟨Z723,(R Z5095 u86 86),Z723,Z723⟩,⟨Z1514,(R Z6657 u46 46),Z1514,Z1514⟩,⟨(R u118 Z2573 118),Z7113,(R u118 Z2573 118),(R u118 Z2573 118)⟩,⟨Z3432,(R (R Z7636 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z181,Z3784,(R Z7775 u104 104),Z181⟩,⟨(R Z906 u2 2),Z5984,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1752,Z6819,Z1752,Z1752⟩,⟨(R u56 Z2876 56),(R Z7242 u46 46),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1184,(R Z6269 u46 46),Z1184,Z1184⟩,⟨(R u121 Z2100 121),Z6930,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3100,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z639,(R Z4766 u8 8),Z639,Z639⟩,⟨(R u91 Z1385 91),Z6519,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z7037,Z2392,Z2392⟩,⟨(R u56 Z3279 56),(R Z7477 u46 46),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z757,(R Z5214 u86 86),Z757,Z757⟩,⟨Z1542,Z6714,Z1542,Z1542⟩,⟨Z2626,Z7135,Z2626,Z2626⟩,⟨Z3508,(R Z7663 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3859,(R (R (R (R Z7797 u44 44) u46 46) u104 104) u108 108),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u91 Z982 91),Z6032,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z6844,Z1854,Z1854⟩,⟨(R u121 Z2931 121),(R Z7271 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z507,(R Z4328 u86 86),Z507,Z507⟩,⟨(R u56 Z1219 56),(R Z6320 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2165 u108 108),(R Z6949 u82 82),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z3180 u54 54),Z7394,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z672,(R (R Z4812 u8 8) u86 86),Z672,Z672⟩,⟨(R u27 Z1404 27),Z6585,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,Z7057,Z2432,Z2432⟩,⟨(R Z3315 u120 120),(R Z7513 u82 82),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z777,Z5400,Z777,Z777⟩,⟨(R u91 Z1586 91),Z6737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R (R Z7154 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3596,Z7695,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31151 ok31151)
