import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s16750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135802303250492) (lf 57349) (lf 57349)) (node (lf 1466515) (lf 1071978764487606352) (lf 1466515) (lf 1466515)) (lf 57731273269289) (lf 3342703)) (node (node (lf 9961593105864873598982) (lf 122054918258696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 68723570860085) (lf 8389566565) (lf 1135001674567352348)) (node (node (lf 51129237069845) (lf 7305577264003856629774) (lf 51129237069845) (lf 51129237069845)) (lf 98531217785703672605851654) (lf 9445881521099734106302) (lf 1008901985586118702)) (node (node (lf 8412526040113556504708) (lf 999883785980477466) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68725987057693) (lf 3195179) (lf 1135039061855010902))) (node (node (node (lf 1335443) (lf 12013240400) (lf 1335443) (lf 1335443)) (node (lf 466967) (lf 15972810860) (lf 466967) (lf 466967)) (lf 9150666052579048063144) (lf 3539325)) (node (node (lf 117108257235091) (lf 78072573444108) (lf 117108257235091) (lf 117108257235091)) (lf 103915996946589) (lf 974935) (lf 1144046257217454108)) (node (node (lf 10551816850382935736334) (lf 891790797719519246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 128106595147913) (lf 141304358904001) (lf 1008922876307046484)) (node (node (lf 7046766601) (lf 90167201890340) (lf 7046766601) (lf 7046766601)) (lf 140202699579551) (lf 3522875) (lf 98417297514532))) (node (node (node (lf 2617319431) (lf 738665108095467528) (lf 2617319431) (lf 2617319431)) (lf 4362543157) (lf 140203907735783) (lf 1080949682676662296)) (node (node (lf 14429642899) (lf 11006148620) (lf 14429642899) (lf 14429642899)) (lf 12953575611) (lf 8389615675) (lf 131952939434024)) (node (node (lf 12953313437) (lf 1071934784022478862) (lf 12953313437) (lf 12953313437)) (lf 7449862223) (lf 3211529) (lf 8265006135112823734324)) (node (node (lf 163834346553390) (lf 140750105870396) (lf 163834346553390) (lf 163834346553390)) (lf 126459139874978) (lf 3260747) (lf 103358119960588))) (node (node (node (lf 9740061028098481635332) (lf 7305649318299359805448) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 9150449853405299277976) (lf 2056437) (lf 6641584557038233780252)) (node (node (lf 12416393353) (lf 127550328799244) (lf 12416393353) (lf 12416393353)) (lf 12953559225) (lf 141304224719037) (lf 1080969474959999016)) (node (node (lf 15235063971) (lf 9932767252) (lf 15235063971) (lf 15235063971)) (lf 1761367) (lf 3522841) (lf 9371954901322555981888)) (node (node (lf 131404458745999) (lf 1071965570348056646) (lf 131404458745999) (lf 131404458745999)) (lf 108203214755541699262988326) (lf 3440993) (lf 1071955127135223822)))) (node (node (node (node (lf 155655) (lf 108863664291910) (lf 155655) (lf 155655)) (node (lf 93091568025198314593337380) (lf 14898937948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 13282196222757368004648) (lf 3473779)) (node (node (lf 1163400) (lf 140746616209416) (lf 1163400) (lf 1163400)) (lf 68723839311901) (lf 16712114405) (lf 1080966175619760156)) (node (node (lf 33537050976269) (lf 7305604285601620901902) (lf 33537050976269) (lf 33537050976269)) (lf 117661167575174) (lf 2105473) (lf 1116991675178090548)) (node (node (lf 11342766243) (lf 122056126218266) (lf 11342766243) (lf 11342766243)) (lf 12839492374438441861148) (lf 3211569) (lf 9298276029010826690656))) (node (node (node (lf 2483101701) (lf 135805256138832) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 127550597431388) (lf 1515687) (lf 1515687)) (lf 7449976939) (lf 3539327)) (node (node (lf 117110136316053) (lf 846758097832804364) (lf 117110136316053) (lf 117110136316053)) (lf 9298023808194401697964) (lf 2023639) (lf 774711505487986718)) (node (node (lf 12819095707) (lf 78071500242958) (lf 12819095707) (lf 12819095707)) (lf 876623) (lf 141303956250849) (lf 131956429127776)) (node (node (lf 128104447402121) (lf 11006738468) (lf 128104447402121) (lf 128104447402121)) (lf 139652943757470) (lf 3375425) (lf 806234502379896840))) (node (node (node (lf 4764852231) (lf 9126903816) (lf 4764852231) (lf 4764852231)) (lf 4362543145) (lf 139654084813030) (lf 1144008873553674264)) (node (node (lf 1253401) (lf 103360267517964) (lf 1253401) (lf 1253401)) (lf 12819325087) (lf 16980598971) (lf 7084333443002902364200)) (node (node (lf 1286297) (lf 6936669407425293664276) (lf 1286297) (lf 1286297)) (lf 1513262256791076936) (lf 3195149) (lf 1135039059573309492)) (node (node (lf 1540269) (lf 999907975236288582) (lf 1540269) (lf 1540269)) (lf 13134604255219359170596) (lf 3211601) (lf 16576544780))) (node (node (node (lf 11342520455) (lf 8191093033839028895752) (lf 11342520455) (lf 11342520455)) (lf 105016045559963) (lf 2056439) (lf 1080956280014962716)) (node (node (lf 10404369013426501156891) (lf 753676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 581699) (lf 140754468896956) (lf 1080973873006575656)) (node (node (lf 10773348927599102173218) (lf 1153002877057892372) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1108007568553951430) (lf 3293467) (lf 9298276011418640646208)) (node (node (lf 4362461225) (lf 14898937936) (lf 4362461225) (lf 4362461225)) (lf 131407143526599) (lf 3457383) (lf 1044933529773604884)))) (node (node (node (node (lf 548883) (lf 108857825738803) (lf 548883) (lf 548883)) (node (lf 103916265447573) (lf 17180917852) (lf 103916265447573) (lf 103916265447573)) (lf 132506789404841) (lf 3424633)) (node (node (lf 10403094675) (lf 1044909887589253128) (lf 10403094675) (lf 10403094675)) (lf 106115557187757) (lf 16980549845) (lf 8265042150715703230492)) (node (node (lf 10478164998020038606868) (lf 7305649321597894688782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 57729796874311) (lf 70927023808609) (lf 1135009372222488634)) (node (node (lf 15503515811) (lf 108862657576996) (lf 15503515811) (lf 15503515811)) (lf 53332690001951) (lf 3424565) (lf 1117024664285020260))) (node (node (node (lf 11074084997) (lf 753715) (lf 11074084997) (lf 11074084997)) (node (lf 1466519) (lf 1071984262045859944) (lf 1466519) (lf 1466519)) (lf 200118431989860) (lf 1134999473396146216)) (node (node (lf 7822230220957885309074) (lf 81370034634764) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362592315) (lf 141303956185273) (lf 1144008873956327454)) (node (node (lf 12819095695) (lf 1152999578523009038) (lf 12819095695) (lf 12819095695)) (lf 1486246157188972610) (lf 9482770506747171569856) (lf 136355549380728)) (node (node (lf 128105521160329) (lf 108864268189756) (lf 128105521160329) (lf 128105521160329)) (lf 70925010329681) (lf 3522881) (lf 12013600776))) (node (node (node (lf 13355786375) (lf 74774038544392) (lf 13355786375) (lf 13355786375)) (lf 12416622761) (lf 139654017630382) (lf 1080973871932833816)) (node (node (lf 1261038683667218440) (lf 999907975236206604) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 9371810785588751483038) (lf 68727732019293) (lf 9150395800859894513704)) (node (node (lf 1843353) (lf 7305649324896429572116) (lf 1843353) (lf 1843353)) (lf 184724396580936) (lf 3326221) (lf 1135039059975962682)) (node (node (lf 516143) (lf 1153030364848586822) (lf 516143) (lf 516143)) (lf 15638241445) (lf 3359063) (lf 16576643084))) (node (node (node (lf 147336437276676) (lf 103363220307976) (lf 147336437276676) (lf 147336437276676)) (lf 1126004373065261234) (lf 1859795) (lf 837764099160358940)) (node (node (lf 837756402579759250) (lf 15972810764) (lf 837756402579759250) (lf 837756402579759250)) (lf 1876169) (lf 115457138711704186634616894) (lf 9371954888128416448552)) (node (node (lf 125905424130211) (lf 738675006653104154) (lf 125905424130211) (lf 125905424130211)) (lf 6376104027) (lf 3440927) (lf 9371954905720602493000)) (node (node (lf 20401618984) (lf 17180917840) (lf 20401618984) (lf 20401618984)) (lf 9076843046387410583718) (lf 3244397) (lf 891811143516471332)))) (node (node (node (node (lf 1204357) (lf 1466448) (lf 1204357) (lf 1204357)) (node (lf 134702859460773) (lf 140752387571806) (lf 134702859460773) (lf 134702859460773)) (lf 136905372803273) (lf 3219847)) (node (node (lf 1220629) (lf 9529573388) (lf 1220629) (lf 1220629)) (lf 106115557138605) (lf 2023543) (lf 9298167905236374257692)) (node (node (lf 12684861589) (lf 7305757407988951777294) (lf 12684861589) (lf 12684861589)) (lf 1477224663142154248) (lf 70926889590849) (lf 1116998272247857216)) (node (node (lf 2751782921) (lf 11006509092) (lf 2751782921) (lf 2751782921)) (lf 105784551419033653416149022) (lf 3473719) (lf 1144050660901109880))) (node (node (node (lf 1351813) (lf 16576774236) (lf 1351813) (lf 1351813)) (lf 1368215) (lf 13503584176538450182222) (lf 131956428505155)) (node (node (lf 2080579607) (lf 84667764260876) (lf 2080579607) (lf 2080579607)) (lf 4228341807) (lf 1121531563521933496) (lf 837764099965665320)) (node (node (lf 105014032031887) (lf 9530343438) (lf 105014032031887) (lf 105014032031887)) (lf 5436465167) (lf 3293443) (lf 1144052855360962684)) (node (node (lf 1044936279962468488) (lf 122058407919676) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 17181712606) (lf 3490121) (lf 98415820259340))) (node (node (node (lf 13355901063) (lf 6051198663690790535176) (lf 13355901063) (lf 13355901063)) (lf 16711688377) (lf 17181843688) (lf 1135039057694261272)) (node (node (lf 10268893321) (lf 1153030364848504844) (lf 10268893321) (lf 10268893321)) (lf 8657575993) (lf 68727329366109) (lf 9150422822457658785832)) (node (node (lf 303139) (lf 846758101054357524) (lf 303139) (lf 303139)) (lf 1744981) (lf 3326223) (lf 9371846814931498893376)) (node (node (lf 7449468943) (lf 13288439878) (lf 7449468943) (lf 7449468943)) (lf 61029942616135) (lf 3293533) (lf 806234502782550030))) (node (node (node (lf 1171471) (lf 74772965359624) (lf 1171471) (lf 1171471)) (lf 35738222026805) (lf 2007157) (lf 1008900885000749084)) (node (node (lf 102265185853586) (lf 130849266434060) (lf 102265185853586) (lf 102265185853586)) (lf 1745029) (lf 141304358756543) (lf 9298275998224501112872)) (node (node (lf 6641602578041397330052) (lf 108861986488346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 53332555816989) (lf 3326245) (lf 1135039060915486792)) (node (node (lf 417811) (lf 130849266434128) (lf 417811) (lf 417811)) (lf 57731273498697) (lf 3162479) (lf 1071955128611618852))))) (node (node (node (node (node (lf 155653) (lf 1044938479656304700) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 127550597431376) (lf 1482805) (lf 1482805)) (lf 66527500738633) (lf 3482023)) (node (node (lf 11745353871) (lf 127552476479496) (lf 11745353871) (lf 11745353871)) (lf 68723570860061) (lf 8389566517) (lf 1144008873822109724)) (node (node (lf 33537051025421) (lf 666610815545278478) (lf 33537051025421) (lf 33537051025421)) (lf 98531217821735768159698950) (lf 9445881521099733975230) (lf 837768498280611892)) (node (node (lf 8412526040113757855876) (lf 84669643751450) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68725718556701) (lf 3309867) (lf 1117024664016584800))) (node (node (node (lf 89070240841860) (lf 7986708560) (lf 89070240841860) (lf 89070240841860)) (node (lf 93696104730989123072213014) (lf 17180917868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8855486620552901755048) (lf 3359103)) (node (node (lf 117110136283283) (lf 1071934784021839884) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 2040055) (lf 9298275991627431346204)) (node (node (lf 10551960982613777399822) (lf 8191246159524894654478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15638012041) (lf 141304224751857) (lf 1117009267364134996)) (node (node (lf 89464347826474012186542088) (lf 11006607396) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139653010940118) (lf 3277117) (lf 16576544819))) (node (node (node (lf 4764803079) (lf 846751500762972168) (lf 4764803079) (lf 4764803079)) (lf 3825639465) (lf 132507192058031) (lf 9297861658262689251352)) (node (node (lf 14429708439) (lf 90166127788044) (lf 14429708439) (lf 14429708439)) (lf 12953575599) (lf 8523833435) (lf 1144008874627416104)) (node (node (lf 1302681) (lf 999877189850349582) (lf 1302681) (lf 1302681)) (lf 6375989263) (lf 3227913) (lf 1080969475765305396)) (node (node (lf 163834346553378) (lf 103361341521980) (lf 163834346553378) (lf 163834346553378)) (lf 1876069) (lf 3293515) (lf 103366105989132))) (node (node (node (lf 9740205152082650513412) (lf 738665111048454152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1531963) (lf 2007267) (lf 6862945485923151052828)) (node (node (lf 1269787) (lf 7248412684) (lf 1269787) (lf 1269787)) (lf 17248559293) (lf 140754468946164) (lf 9150449844055423057960)) (node (node (lf 1017911383462019235) (lf 81370035126292) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 12618104422856248573974) (lf 3162395) (lf 1117024661869101120)) (node (node (lf 104465350049934) (lf 8781650087062056714310) (lf 104465350049934) (lf 104465350049934)) (lf 131407277777123) (lf 3514795) (lf 806234503185203220)))) (node (node (node (node (lf 286727) (lf 108859637760070) (lf 286727) (lf 286727)) (node (lf 93091568025198314593337364) (lf 15570108508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 132506789404901) (lf 3252619)) (node (node (lf 1812111379) (lf 999873890375925768) (lf 1812111379) (lf 1812111379)) (lf 68723570810909) (lf 16712114389) (lf 7379562406379015110684)) (node (node (lf 51129237020685) (lf 84671925010446) (lf 51129237020685) (lf 51129237020685)) (lf 126457260597382) (lf 70927023841401) (lf 1135006073687605300)) (node (node (lf 11745435815) (lf 84669643849754) (lf 11745435815) (lf 11745435815)) (lf 12839492372788973043740) (lf 3309873) (lf 9372063005305799114848))) (node (node (node (lf 1409392645) (lf 12013371472) (lf 1409392645) (lf 1409392645)) (node (lf 1515671) (lf 1071984262045827164) (lf 1515671) (lf 1515671)) (lf 893035) (lf 131951864864796)) (node (node (lf 117110136348821) (lf 891794094777597964) (lf 117110136348821) (lf 117110136348821)) (lf 9298023808194401697948) (lf 113643749955258445950943288) (lf 1080956280149180446)) (node (node (lf 14966579355) (lf 999877188910710798) (lf 14966579355) (lf 14966579355)) (lf 745539) (lf 141303956250817) (lf 1117015864433901664)) (node (node (lf 101716168319113) (lf 130852890460196) (lf 101716168319113) (lf 101716168319113)) (lf 1843297) (lf 3408193) (lf 846775145363636232))) (node (node (node (lf 9597689991) (lf 74772964802568) (lf 9597689991) (lf 9597689991)) (lf 4362543129) (lf 131957436235950) (lf 8265006119719660945432)) (node (node (lf 10330428896601853558792) (lf 108857020432396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17114325179) (lf 17114816699) (lf 9297942731852075089960)) (node (node (lf 1581213) (lf 7305604288900155785236) (lf 1581213) (lf 1581213)) (lf 1513262256791076936) (lf 3244301) (lf 8265006138411358617658)) (node (node (lf 12617883812) (lf 1044943972181082182) (lf 12617883812) (lf 12617883812)) (lf 15638241507) (lf 3244369) (lf 417804))) (node (node (node (lf 13490135177) (lf 738665112927502344) (lf 13490135177) (lf 13490135177)) (lf 138001528627387) (lf 2056419) (lf 9150341751067296202780)) (node (node (lf 10404369013426366930962) (lf 14898937868) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 680003) (lf 2089087) (lf 1080987067146305576)) (node (node (lf 10773348921001831055364) (lf 9932996628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1108007568553951382) (lf 3326235) (lf 9372062987713613070400)) (node (node (lf 167130062766120) (lf 15570108496) (lf 167130062766120) (lf 167130062766120)) (lf 127008828350631) (lf 3309929) (lf 1071955127537877012)))) (node (node (node (node (lf 548899) (lf 108859637858374) (lf 548899) (lf 548899)) (node (lf 134702859493557) (lf 127558247841886) (lf 134702859493557) (lf 134702859493557)) (lf 136904835915945) (lf 3449251)) (node (node (lf 10403111059) (lf 693632409685573644) (lf 10403111059) (lf 10403111059)) (lf 139101174472891) (lf 16980549813) (lf 9298059818845317169180)) (node (node (lf 10537361557) (lf 738668409583337486) (lf 10537361557) (lf 10537361557)) (lf 44535120453641) (lf 70927023808577) (lf 954868685662224448)) (node (node (lf 15503581351) (lf 891802892347424804) (lf 15503581351) (lf 15503581351)) (lf 69825498701855) (lf 3506485) (lf 1135039062794535012))) (node (node (node (lf 1122437) (lf 1466460) (lf 1122437) (lf 1122437)) (lf 1564839) (lf 200119438647402) (lf 105564659540032)) (node (node (lf 7822230218758660702340) (lf 81371108376588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362592303) (lf 1153058410315284712) (lf 1135039058096914462)) (node (node (lf 14966579343) (lf 9530212366) (lf 14966579343) (lf 14966579343)) (lf 5436465223) (lf 9482770506746634698944) (lf 138554572636284)) (node (node (lf 828755251310133384) (lf 891816086486958140) (lf 828755251310133384) (lf 828755251310133384)) (lf 70925010313297) (lf 3547567) (lf 1044933528968298504))) (node (node (node (lf 10134610055) (lf 1152996279987568648) (lf 10134610055) (lf 10134610055)) (lf 12416622745) (lf 141303419363561) (lf 1080987066072563736)) (node (node (lf 1261038683667202056) (lf 1044943972181000204) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 1581121) (lf 70926889492573) (lf 9297969753449839362088)) (node (node (lf 1843393) (lf 738671708118220820) (lf 1843393) (lf 1843393)) (lf 6107619411) (lf 3162383) (lf 8265042170506912530496)) (node (node (lf 385039) (lf 13288308806) (lf 385039) (lf 385039)) (lf 16443547813) (lf 3178845) (lf 122057803939852))) (node (node (node (lf 17985282052) (lf 108860778528776) (lf 17985282052) (lf 17985282052)) (lf 9224227824150620029082) (lf 1859763) (lf 864785696924631068)) (node (node (lf 86871888846994) (lf 17180917772) (lf 86871888846994) (lf 86871888846994)) (lf 1646725) (lf 115457138711701987074490430) (lf 1080989266169593896)) (node (node (lf 99517413531813) (lf 846761398515499034) (lf 99517413531813) (lf 99517413531813)) (lf 6241869851) (lf 3490079) (lf 1080989268317077576)) (node (node (lf 1466419) (lf 122052099670096) (lf 1466419) (lf 1466419)) (lf 9076870067985174806694) (lf 3260781) (lf 98417297195044)))) (node (node (node (node (lf 1335429) (lf 974928) (lf 1335429) (lf 1335429)) (node (lf 6936804533563976614036) (lf 15570141288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 136905372803241) (lf 3375485)) (node (node (lf 29139004497941) (lf 78071499702284) (lf 29139004497941) (lf 29139004497941)) (lf 139101174472885) (lf 991351) (lf 9371954881531346681884)) (node (node (lf 103364630364308) (lf 103363622961166) (lf 103364630364308) (lf 103364630364308)) (lf 12101532530700077023240) (lf 70926889394241) (lf 1135012670757371968)) (node (node (lf 2751766537) (lf 90166128148516) (lf 2751766537) (lf 2751766537)) (lf 105785658228184424664121374) (lf 3359035) (lf 1144052859924365436))) (node (node (node (lf 1105927) (lf 130853897093212) (lf 1105927) (lf 1105927)) (lf 2023591) (lf 13503516619794991923246) (lf 774704908015468568)) (node (node (lf 5838675991) (lf 10334978060) (lf 5838675991) (lf 5838675991)) (lf 8523341883) (lf 1153058410315186360) (lf 864785697729937448)) (node (node (lf 122606218076303) (lf 130851414065166) (lf 122606218076303) (lf 122606218076303)) (lf 6375989319) (lf 3318163) (lf 1080987067548958766)) (node (node (lf 1044936279962452104) (lf 127555966140476) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6913040483) (lf 3539273) (lf 98416222961676))) (node (node (node (lf 13356032135) (lf 81372987424776) (lf 13356032135) (lf 13356032135)) (lf 12416524441) (lf 1007667) (lf 9372080980121890029592)) (node (node (lf 10268876937) (lf 655372) (lf 10268876937) (lf 10268876937)) (lf 11806492703664705601592) (lf 68726792364093) (lf 9297996775047603634216)) (node (node (lf 319523) (lf 108861583835156) (lf 319523) (lf 319523)) (lf 14295916693) (lf 3375385) (lf 1080987068756918336)) (node (node (lf 7449468967) (lf 130855172161606) (lf 7449468967) (lf 7449468967)) (lf 57731273252903) (lf 3342685) (lf 98415820800014))) (node (node (node (lf 1216014782356905990) (lf 1044909887320621064) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 35738222026781) (lf 8389599349) (lf 1026915283510263836)) (node (node (lf 1286173) (lf 122053039210508) (lf 1286173) (lf 1286173)) (lf 125358554284164) (lf 140204578824415) (lf 9372062974519473537064)) (node (node (lf 8412526040113757855906) (lf 891797395863027738) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 68725718605853) (lf 3375401) (lf 1144046260170244168)) (node (node (lf 1482931) (lf 140746079043664) (lf 1482931) (lf 1482931)) (lf 57731273498665) (lf 3211631) (lf 12617932860))))) (node (node (node (node (node (lf 286725) (lf 1071960077420576828) (lf 286725) (lf 286725)) (node (lf 33538661720085) (lf 130849266565200) (lf 33538661720085) (lf 33538661720085)) (lf 66527500738601) (lf 3391859)) (node (node (lf 95668115988614) (lf 9127690248) (lf 95668115988614) (lf 95668115988614)) (lf 35738221977629) (lf 7852433461) (lf 1080959578549895196)) (node (node (lf 51129237069837) (lf 81373390077966) (lf 51129237069837) (lf 51129237069837)) (lf 127008023044231) (lf 9445881518900173848766) (lf 864790096044884020)) (node (node (lf 6912548903) (lf 1071941381092147226) (lf 6912548903) (lf 6912548903)) (lf 12839492374438441861204) (lf 3326251) (lf 1135039062526099552))) (node (node (node (lf 872488965) (lf 16576643152) (lf 872488965) (lf 872488965)) (node (lf 1515699) (lf 140753461313646) (lf 1515699) (lf 1515699)) (lf 9150634525732254580904) (lf 3383707)) (node (node (lf 117108525703317) (lf 1152999578522468364) (lf 117108525703317) (lf 117108525703317)) (lf 139100905906333) (lf 2089207) (lf 9372062967922403770396)) (node (node (lf 10671579287) (lf 891790798793261070) (lf 10671579287) (lf 10671579287)) (lf 127556839325832) (lf 141304224686305) (lf 1135023665873649748)) (node (node (lf 92919941079177) (lf 122056797306916) (lf 92919941079177) (lf 92919941079177)) (lf 123160269340830) (lf 3309885) (lf 98415417589768))) (node (node (node (lf 1543626759) (lf 891787497707765768) (lf 1543626759) (lf 1543626759)) (lf 3825639449) (lf 140203907735727) (lf 1080956279746527256)) (node (node (lf 14429642887) (lf 90167201529868) (lf 14429642887) (lf 14429642887)) (lf 17114341567) (lf 8523833403) (lf 6641611585233067819048)) (node (node (lf 1581215) (lf 1044913186124136462) (lf 1581215) (lf 1581215)) (lf 7449731087) (lf 3326217) (lf 1080973873811882036)) (node (node (lf 12617883812) (lf 13288210502) (lf 12617883812) (lf 12617883812)) (lf 64328745951333) (lf 3342667) (lf 108863664209932))) (node (node (node (lf 9740205152083657170950) (lf 90169080578056) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094124059) (lf 2007251) (lf 7084306414808068325404)) (node (node (lf 50031738724379) (lf 130849266335756) (lf 50031738724379) (lf 50031738724379)) (lf 17248559289) (lf 140754468946108) (lf 9298023796645367906344)) (node (node (lf 1351717) (lf 999880487445594132) (lf 1351717) (lf 1351717)) (lf 122609976631495) (lf 3195163) (lf 1135039060378615872)) (node (node (lf 130854635823270) (lf 1153030364848816198) (lf 130854635823270) (lf 130854635823270)) (lf 131407277777095) (lf 3391845) (lf 891811142442729492)))) (node (node (node (node (lf 548871) (lf 135802974240838) (lf 548871) (lf 548871)) (node (lf 93091568007182266614972436) (lf 884828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 136904835916005) (lf 3375481)) (node (node (lf 1812127763) (lf 74774039199752) (lf 1812127763) (lf 1812127763)) (lf 11658900734477227950108) (lf 16712114357) (lf 8265006121918684200988)) (node (node (lf 51131384569877) (lf 693632414114856974) (lf 51131384569877) (lf 51131384569877)) (lf 126458200121478) (lf 70927023841377) (lf 1144013272942362676)) (node (node (lf 11342766215) (lf 1044919783193903130) (lf 11342766215) (lf 11342766215)) (lf 1826911) (lf 3326257) (lf 9372081019704308629600))) (node (node (node (lf 2483134469) (lf 16576774224) (lf 2483134469) (lf 2483134469)) (node (lf 1564851) (lf 130849266565212) (lf 1564851) (lf 1564851)) (lf 909419) (lf 864783491928686632)) (node (node (lf 6641530511650192507012) (lf 81369229328396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808194401632412) (lf 13872528070710259515448) (lf 9297915704756752678942)) (node (node (lf 10671546511) (lf 78072573984782) (lf 10671546511) (lf 10671546511)) (lf 876611) (lf 141303419248833) (lf 1135030262943416416)) (node (node (lf 128105521160357) (lf 90167201988644) (lf 128105521160357) (lf 128105521160357)) (lf 53332690051153) (lf 3440961) (lf 891811141637423112))) (node (node (node (lf 10134560903) (lf 999873890375270408) (lf 10134560903) (lf 10134560903)) (lf 8120705081) (lf 139654084812974) (lf 9298023787849274884120)) (node (node (lf 1261021641035644936) (lf 13288128524) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 17114325167) (lf 139654890217658) (lf 6862999535715749363752)) (node (node (lf 1843357) (lf 693635711844433940) (lf 1843357) (lf 1843357)) (lf 184723389923400) (lf 3260685) (lf 1080969476167958586)) (node (node (lf 1433647) (lf 108858899562566) (lf 1433647) (lf 1433647)) (lf 15369789605) (lf 3293521) (lf 1466380))) (node (node (node (lf 13490266249) (lf 8781388844198808289288) (lf 13490266249) (lf 13490266249)) (lf 138001394393243) (lf 2056403) (lf 9297915703657241051164)) (node (node (lf 10404369013426501148690) (lf 15570108428) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 811075) (lf 70927023726687) (lf 9150593959243499175976)) (node (node (lf 10773348927599102173188) (lf 81371108966420) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1108003719927611542) (lf 3490077) (lf 9372081002112122585152)) (node (node (lf 20401471528) (lf 884816) (lf 20401471528) (lf 20401471528)) (lf 131407143297191) (lf 3178861) (lf 846775146571595802)))) (node (node (node (node (lf 9518817198302440767492) (lf 1044943977214443590) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716973625493) (lf 14899052638) (lf 101716973625493) (lf 101716973625493)) (lf 132506789388457) (lf 3506553)) (node (node (lf 14161240211) (lf 891790796242665484) (lf 14161240211) (lf 14161240211)) (lf 103916399665325) (lf 16443416757) (lf 1080987066340999196)) (node (node (lf 12684861595) (lf 90169483231246) (lf 12684861595) (lf 12684861595)) (lf 57729259986953) (lf 70927023611969) (lf 1008911881190768704)) (node (node (lf 15503515783) (lf 8191246171619522560036) (lf 15503515783) (lf 15503515783)) (lf 69825364451359) (lf 3359031) (lf 1117024664419237990))) (node (node (node (lf 11074183301) (lf 974940) (lf 11074183301) (lf 11074183301)) (lf 1564823) (lf 200119438647396) (lf 136350985551939)) (node (node (lf 7822230220957683957892) (lf 846761396367736844) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362592287) (lf 9445854497302812360888) (lf 783720904437121064)) (node (node (lf 14966841503) (lf 122055320911886) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 9482770504547611443392) (lf 139654084264062)) (node (node (lf 1044936279962468516) (lf 12617121852) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1585337444088922192) (lf 3162439) (lf 1112516660436992008))) (node (node (node (lf 11208351879) (lf 6051171642093026263048) (lf 11208351879) (lf 11208351879)) (lf 16711622837) (lf 16175186152) (lf 9298167903037351002136)) (node (node (lf 10268893333) (lf 108858899480588) (lf 10268893333) (lf 10268893333)) (lf 4362592317) (lf 70926889492541) (lf 7084387486198430908456)) (node (node (lf 1008911880251736216) (lf 738671709997269012) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 14430150867) (lf 3211535) (lf 1080973874617188416)) (node (node (lf 909359) (lf 122059079008326) (lf 909359) (lf 909359)) (lf 1099005867797004452) (lf 3195229) (lf 127555362160652))) (node (node (node (lf 17985404941) (lf 891787499184635912) (lf 17985404941) (lf 17985404941)) (lf 1126004372998078618) (lf 1728691) (lf 900814493943660572)) (node (node (lf 102265185861787) (lf 127550328897548) (lf 102265185861787) (lf 102265185861787)) (lf 15369674953) (lf 141304358985967) (lf 1080990365681238056)) (node (node (lf 125905692598437) (lf 846761399589240858) (lf 125905692598437) (lf 125905692598437)) (lf 6376087579) (lf 3195173) (lf 1080990367828721736)) (node (node (lf 434227) (lf 127550328897616) (lf 434227) (lf 434227)) (lf 1908841) (lf 3309933) (lf 135800692539428)))) (node (node (node (node (lf 1204359) (lf 2023504) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 130857453863016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 132506789159081) (lf 3391869)) (node (node (lf 46732801155093) (lf 999877188910170124) (lf 46732801155093) (lf 46732801155093)) (lf 139101174472877) (lf 1040503) (lf 1117024659453181980)) (node (node (lf 1302559) (lf 891790796914212878) (lf 1302559) (lf 1302559)) (lf 15638012103) (lf 70926620958785) (lf 1144019870012129344)) (node (node (lf 7046766629) (lf 999889283538616356) (lf 7046766629) (lf 7046766629)) (lf 105785658228184424395685918) (lf 3440955) (lf 9372081032898448162936))) (node (node (node (lf 1006706695) (lf 639585914816921608) (lf 1006706695) (lf 1006706695)) (lf 9076653869361316282518) (lf 13503584176538449985582) (lf 7084252369413516525592)) (node (node (lf 5838725143) (lf 84668569567244) (lf 5838725143) (lf 5838725143)) (lf 8523341871) (lf 8523849851) (lf 1008900885806055464)) (node (node (lf 122608365592719) (lf 140747018862606) (lf 122608365592719) (lf 122608365592719)) (lf 7449731143) (lf 3547567) (lf 8264979113515059462196)) (node (node (lf 163831125229602) (lf 12617351228) (lf 163831125229602) (lf 163831125229602)) (lf 15504023779) (lf 3162443) (lf 98416625664012))) (node (node (node (lf 1122313) (lf 8559955857719852957704) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 111830139851395718072385586) (lf 774706007795548188)) (node (node (lf 12416393365) (lf 6174670860) (lf 12416393365) (lf 12416393365)) (lf 12953575613) (lf 114852675792889672658288700) (lf 9371783751342576058408)) (node (node (lf 811043) (lf 891794096254402580) (lf 811043) (lf 811043)) (lf 16443416725) (lf 3408153) (lf 9150593972437638709312)) (node (node (lf 7449468943) (lf 140750776959046) (lf 7449468943) (lf 7449468943)) (lf 61029808136231) (lf 3162463) (lf 12013649934))) (node (node (node (lf 1216014783430647814) (lf 74774039101448) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 68723839311931) (lf 8121131093) (lf 131952939335708)) (node (node (lf 15944730714125) (lf 127550597431308) (lf 15944730714125) (lf 15944730714125)) (lf 1630279) (lf 140203773386943) (lf 9372080988917983051816)) (node (node (lf 8412490009117514285188) (lf 10335420442) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68725987057749) (lf 3424553) (lf 9372081006510169096264)) (node (node (lf 1532083) (lf 1044957166320730192) (lf 1532083) (lf 1532083)) (lf 66527500755017) (lf 3285391) (lf 12617441340))))) (node (node (node (node (node (lf 548869) (lf 108857020432435) (lf 548869) (lf 548869)) (node (lf 93089501971846011145191444) (lf 140746079174736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 57731139051561) (lf 3424627)) (node (node (lf 1171593) (lf 130851011411976) (lf 1171593) (lf 1171593)) (lf 68723839311925) (lf 16980582645) (lf 1080962877084827676)) (node (node (lf 51131384569883) (lf 666610817424326670) (lf 51131384569883) (lf 51131384569883)) (lf 126458200129735) (lf 9408965512754617893054) (lf 1008905284121002036)) (node (node (lf 6912598055) (lf 10335518746) (lf 6912598055) (lf 6912598055)) (lf 12839366271999406669852) (lf 3178801) (lf 1144046261780856928))) (node (node (node (lf 1409359877) (lf 127555362160720) (lf 1409359877) (lf 1409359877)) (node (lf 1564857) (lf 122053039210588) (lf 1564857) (lf 1564857)) (lf 9150666052578913616040) (lf 3441023)) (node (node (lf 117108257235077) (lf 693635708220506124) (lf 117108257235077) (lf 117108257235077)) (lf 7084401006900703232156) (lf 2023655) (lf 9372080982320913285148)) (node (node (lf 10671579279) (lf 9530114062) (lf 10671579279) (lf 10671579279)) (lf 745551) (lf 141304224686273) (lf 1144030865128407124)) (node (node (lf 128104447402149) (lf 127554355527716) (lf 128104447402149) (lf 128104447402149)) (lf 139653010940062) (lf 3350935) (lf 806222407751811080))) (node (node (node (lf 2617368583) (lf 74772159496200) (lf 2617368583) (lf 2617368583)) (lf 8120639541) (lf 140203773452463) (lf 1008900884732313624)) (node (node (lf 7895918115861830975622) (lf 12616957964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325103) (lf 17114833147) (lf 6862972514117985091624)) (node (node (lf 1843359) (lf 1071934784022609934) (lf 1843359) (lf 1843359)) (lf 53331750412361) (lf 3178765) (lf 9298167918430513791028)) (node (node (lf 1417380) (lf 108857825820742) (lf 1417380) (lf 1417380)) (lf 59930430971941) (lf 3178833) (lf 12013142028))) (node (node (node (lf 9740205152083657170948) (lf 738665111853760520) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 94905178124558541550665754) (lf 2007219) (lf 8264898035527627112476)) (node (node (lf 10404368998033204142098) (lf 140746078945292) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153027620231151800) (lf 139105000128700) (lf 9371810772940340330536)) (node (node (lf 55528894308389) (lf 81371108868116) (lf 55528894308389) (lf 55528894308389)) (lf 122609976533143) (lf 3277083) (lf 1144046259633373248)) (node (node (lf 1071961176664227982) (lf 753744) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 128108608413863) (lf 3408231) (lf 12013699092)))) (node (node (node (node (lf 286739) (lf 13289021510) (lf 286739) (lf 286739)) (node (lf 103916265447589) (lf 15972810844) (lf 103916265447589) (lf 103916265447589)) (lf 136905372803303) (lf 3408249)) (node (node (lf 10134659219) (lf 1071931485487595528) (lf 10134659219) (lf 10134659219)) (lf 11658900736126696718364) (lf 16980549861) (lf 1080969474154692636)) (node (node (lf 51131384569869) (lf 693632415188598798) (lf 51131384569869) (lf 51131384569869)) (lf 1646665) (lf 70927023841345) (lf 864793394579767354)) (node (node (lf 15503532199) (lf 891802891542118436) (lf 15503532199) (lf 15503532199)) (lf 69825498701915) (lf 3391797) (lf 1080990369707769956))) (node (node (node (lf 10000343173) (lf 135805658841168) (lf 10000343173) (lf 10000343173)) (node (lf 1466535) (lf 1071978764487721054) (lf 1466535) (lf 1466535)) (lf 1007723) (lf 1116985074618228776)) (node (node (lf 7822122132367603810436) (lf 9932275724) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9298023808193998979228) (lf 13872528070710259417144) (lf 1008900885134966814)) (node (node (lf 14966579351) (lf 1071934784022380558) (lf 14966579351) (lf 14966579351)) (lf 876635) (lf 9482770506747171700960) (lf 1144037462198173792)) (node (node (lf 128104447385737) (lf 1071946878650515492) (lf 128104447385737) (lf 128104447385737)) (lf 70925010329693) (lf 3506497) (lf 98415418146824))) (node (node (node (lf 11208302727) (lf 1044909887320064008) (lf 11208302727) (lf 11208302727)) (lf 8120639513) (lf 1144046262788341934) (lf 9371810764144247308312)) (node (node (lf 1261038683667218452) (lf 108857825738764) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 17114325151) (lf 2072701) (lf 7084360464600666636328)) (node (node (lf 1581209) (lf 693635712649740308) (lf 1581209) (lf 1581209)) (lf 184724396580942) (lf 3293453) (lf 9298167921729048674362)) (node (node (lf 385063) (lf 1071965570347958342) (lf 385063) (lf 385063)) (lf 16443580645) (lf 3342673) (lf 12013240332))) (node (node (node (lf 7379454317793297612932) (lf 7305757404690416893960) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 855787295844221082) (lf 2056371) (lf 810742501396086812)) (node (node (lf 102814874558611) (lf 884748) (lf 102814874558611) (lf 102814874558611)) (lf 1745097) (lf 115457138711704186634747966) (lf 9298167911833444024360)) (node (node (lf 99517145063587) (lf 7305649328194964455450) (lf 99517145063587) (lf 99517145063587)) (lf 1108007568553853078) (lf 3359007) (lf 9298167929425630068808)) (node (node (lf 20401618990) (lf 15972810832) (lf 20401618990) (lf 20401618990)) (lf 9076870068535266394278) (lf 3195245) (lf 846775147242684452)))) (node (node (node (node (lf 1106053) (lf 655411) (lf 1106053) (lf 1106053)) (node (lf 103915996881045) (lf 130856782774366) (lf 103915996881045) (lf 103915996881045)) (lf 136904835899561) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 78070694395916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139100906021037) (lf 9298276040562678857908) (lf 9150593952646429409308)) (node (node (lf 103914386186389) (lf 738668410388643854) (lf 103914386186389) (lf 103914386186389)) (lf 57729796874249) (lf 70926889590881) (lf 131954281644096)) (node (node (lf 1384489) (lf 8781541981979301953572) (lf 1384489) (lf 1384489)) (lf 105785658228184424664186958) (lf 3424567) (lf 1135043461646352504))) (node (node (node (lf 1220741) (lf 1466476) (lf 1220741) (lf 1220741)) (lf 2023615) (lf 1957999) (lf 138550008840259)) (node (node (lf 7822230220957885309060) (lf 891797393312530444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8523358271) (lf 1153058410315284664) (lf 810742502201393192)) (node (node (lf 87421577519247) (lf 127552879132686) (lf 87421577519247) (lf 87421577519247)) (lf 7449747535) (lf 9482761497348356702400) (lf 1144050656337707128)) (node (node (lf 1044928033423917192) (lf 12617220156) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 17248821471) (lf 3227975) (lf 1071955126732570632))) (node (node (node (lf 13355835527) (lf 78074452492296) (lf 13355835527) (lf 13355835527)) (lf 12953526441) (lf 17181843694) (lf 9371954879332323426328)) (node (node (lf 84122774184073) (lf 1071965570347876364) (lf 84122774184073) (lf 84122774184073)) (lf 8657575997) (lf 70926889361469) (lf 8264979106917989695528)) (node (node (lf 1335331) (lf 846758099980615700) (lf 1335331) (lf 1335331)) (lf 14430134419) (lf 3293455) (lf 9298059838636526469184)) (node (node (lf 7449468967) (lf 127556637229126) (lf 7449468967) (lf 7449468967)) (lf 1892455) (lf 3277149) (lf 130853897093132))) (node (node (node (lf 147336437276676) (lf 9127460872) (lf 147336437276676) (lf 147336437276676)) (lf 1548349) (lf 9224480056518695862450) (lf 954857689472204828)) (node (node (lf 102265051635858) (lf 7248510988) (lf 102265051635858) (lf 102265051635858)) (lf 1876181) (lf 141304358887647) (lf 1117024660258488360)) (node (node (lf 125905424130181) (lf 891797393983979546) (lf 125905424130181) (lf 125905424130181)) (lf 68725987057755) (lf 3309861) (lf 1117024662405972040)) (node (node (lf 483379) (lf 7248511056) (lf 483379) (lf 483379)) (lf 66527500755045) (lf 3342701) (lf 12013830180)))) (node (node (node (node (lf 1335431) (lf 6174670899) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759956) (lf 140753058660456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904835670185) (lf 3416479)) (node (node (lf 46732801187861) (lf 1044913185854963724) (lf 46732801187861) (lf 46732801187861)) (lf 139101174472861) (lf 974951) (lf 1135039057962696732)) (node (node (lf 52228882915343) (lf 108861181181966) (lf 52228882915343) (lf 52228882915343)) (lf 13490512009) (lf 141304359002353) (lf 131954818515016)) (node (node (lf 57727112224777) (lf 1044925280483409956) (lf 57727112224777) (lf 57727112224777)) (lf 140202833862871) (lf 3506491) (lf 12013461516))) (node (node (node (lf 1543577607) (lf 693629111150673928) (lf 1543577607) (lf 1543577607)) (lf 1515577) (lf 13503584176538181550126) (lf 8264843990133075312664)) (node (node (lf 14429659287) (lf 90165322481676) (lf 14429659287) (lf 14429659287)) (lf 8523341855) (lf 8389615707) (lf 1026915284315570216)) (node (node (lf 1302685) (lf 78072574083086) (lf 1302685) (lf 1302685)) (lf 5302181903) (lf 3383707) (lf 1080966177230372916)) (node (node (lf 163834346455074) (lf 130854501072956) (lf 163834346455074) (lf 163834346455074)) (lf 15504007331) (lf 3195211) (lf 98417296834572))) (node (node (node (lf 40134926082057) (lf 84671522357256) (lf 40134926082057) (lf 40134926082057)) (lf 16711622809) (lf 2023669) (lf 774711505353768988)) (node (node (lf 101715094446217) (lf 122052099571724) (lf 101715094446217) (lf 101715094446217)) (lf 17248559295) (lf 141304224768189) (lf 8265006128515753967656)) (node (node (lf 11208532131) (lf 891794097328144404) (lf 11208532131) (lf 11208532131)) (lf 134154714497172) (lf 3424537) (lf 9298167925027583557696)) (node (node (lf 131403384938639) (lf 108858899660870) (lf 131403384938639) (lf 131403384938639)) (lf 108203214782563847118798886) (lf 3318163) (lf 1044933529370951694))) (node (node (node (lf 1216014783430770703) (lf 9127559176) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 33539064504349) (lf 8121131061) (lf 1116987276057837596)) (node (node (lf 33537051025429) (lf 130849266565132) (lf 33537051025429) (lf 33537051025429)) (lf 98530627489893313900199942) (lf 9445881521099734106334) (lf 810743601981456430)) (node (node (lf 8412526037914533249156) (lf 84668570009626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 53332555767837) (lf 3162411) (lf 1080987070233313366)) (node (node (lf 1466531) (lf 122053039210576) (lf 1466531) (lf 1466531)) (lf 66527500754985) (lf 3309935) (lf 103366106251324))))))
set_option maxRecDepth 524288 in
private def p16750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc19d832915d2019c576833305ae0b4c5018aef15c6281a577c0670666080c57188e694070ccc2678af109b6238c5038025076e13dc03a85330a92114c30c8aef14052bc619988dd13f600941db84f700ea14cc2a484530c3227d4577c54114a92bb619e8333065228144728ac313f129560d08a548c0b181422e4aeb92fe28944b1417d803e05f2574c9f311be2b0c4ff45738bc615ca572c5d50b910a3e2f786190b91019e14789b080cb019c0008064851f2764572828e95cf062c0f2427183fa09c2572c4db13a52a4e2548a9295c704cc56d44b185be08f4258853695c3005c00f81c902f92b7e56e89cf0682272256ec337066a278a147c28f13892b6e1db8aa695b313f41d34ad788c611ac2734ad589ee1132569c4c904e12b360e981ee956f0ebc1c44a9984ae0b9a515ca610bd921d61ac838a8aa3169c2a8486f8b1207ba2bfc57f0c2e161a2eac6190ba9211600b801f02f10db6254836c851f0ca44ec8339051e225448c8ac312410a3e19489d9051e021c422886f158621d2147c9d9119a080e012890c82f30a3c10181c902f1289604880f293130094039494195721732486c3291589223e25484a5074517d62fa8339126626242fa888f066e015c0998085010e073443f88e9141e2af455d8a0a8beb223c2fa833706720ecc49e88f3156e015c0998085010e07344448a25157a2aec50f488f8bea0ccc44783b313b9242e01280628beb26242fa8333066e0ce44ed83ab09ee0e9c099891e911f0ccc4e945678bfa159a2fac989159a17d419b833906520c9c1d5890d15a60e9c27c888f1532288426d89be911f250402b8085010e07344478abb121628aa569c33706722b5c56981331281243619c83ab09ee0e9c56b8ad3121a040c56a490d826604ac4864ad78266246a56ac327075613dc1d3811d0ac52b4e19c8329158604cc49c456380ea151c30b856304ca03a2566c989066e0ce444c83ab159a23c2553c4f7074d17d64c483390bea2a9c4994ad1806601ba26fc4df09c211da567c051063e0c2a553c3ab13122a9c566c4f7159704cc1d34ac9833a29a2563c45307ca1122553c3371312283c2fac33706720ca419383ab1532133c1c085f500ae04cc1d3808509ee13e40e68087110e2aec50e890b863a0c2c0c981e48beb24ec49c84f705c60e9c299811d0256114c48589370bea10c403a83c70a8e245430b856301d2039c131808b120a04645534a99958e13dc1d3811d026624e4095890b020a10cc2fac5ed0bea185c2ef85630a9e2a62563c93b1442021c4438025158b2a6c0394ac389b6043c21982e5947601d216fc2df05ca08f255fc20103fe008a54dca3b0865262619a88eb066a2b1c043888115862afc02b8abd142606841a38327158a047409380251412262454d810500e618642a385410c2e018c2b1800901cd2b1e19a833912692b165618335010e220402b8ac3157e0cd404281cd157a2aec5094ac386662b0619a89d4957f0cd419b8a169577009455d4abd87ca0c7418545ab87920b6c2d585e4957706845334ab98bbe162a55bca1113e20eb450c4ab58362037c0374ab3825a04c411e4ab1805601dc51d8430955f177c2fa4aad80720bea555c0c106d5165625282cb0b29140e252850284df07f41374aa982320d7a2e2c5c506612a9e10b82aa92af15442d385ce84df0b2413744b7894612da0ddc4a30375150e30585428977128c25d462392ae188a552c43315471554550c6190bdd29462518a5084cf07dc1334a9f8c4a188a2d5c61f0b5512d6251825d09692a761ba811f01cd2a6e1b981050a92159454cc0710006039a54bc0e7152b29042a341bb883e06ea549c35506d92a462ee86170b8d16463098590951f0274105459b8c4a166a546c4a3082e12d2545c2cd089522f608688bc841707d410549578c4a18322afc55f019d25262d686118c261842301c58f0c1d16c64a4810512ad14f629e85b08bd3180c2f44a8789461224543822909692a26251848d04aa12d2274c4e90ab515762c7855c950f0ef41f8458f8c3e163a2cac4cb0a0514fe29f8595044515f62d686130af9157e2af86130b59031e063823c950b07f425284cb08ed08760fd821c8ba310ac21944e98c4a174210dc1fb04351396274846109c92a0e33286cf04fe1b52540c4a9017e0d541b54a7f894612245374a7d891e139c23583d494f707f41374a75894629d2536c4a314d929e62538191077e0fba53bc46108da0d7a53ac25d091612e2539c7630f2e143c3cc45eb8e2a144c397425b84b606e229dc53b0bd5128611982e686c712841b14a71894606ee12e84ba836f06dc11481ba94df097425c4a6d84be12e2535c489096529a60168a6780e629960f68a638a9218642c44a55862a2952530c6170afd297e2a685d78bfa175a52ec029033e018a2c1c53b0b05296e06d80ac8aef177c2bb4a5980fa28f40df45818c32160252bc1d900f928f651e858094ab010c0314a53885a07540df4a51890e12da2dac6170b69293e2158430949b15fc30b85469497012403e4a498aaa01f2523c07d065206fa522c5470aa7185c2a94a4381b208f2520c6170ac528fe2b28a3d8c32155251dc5f50bbe153a51cc3c7086105de16584cb04e505c60b8817700451bde3ca83fb0ded28de1fc8776946b063c1f74a33817e0daa1efc3bb07bd) (ReplayFast.packedGroup 6 0xcdc2cb4b7986a210c418783c305f50e7608e836107392dde0858a8d070f297c1c345bd86e20cd42de4a9b953601da5bac04905fd2bf61b98afc96e7255c1a740df81be08440564b718856070a5b7c04305fd2db615e84ee96d7005c00f818096d307540e04a75864201443054417882e29d417d4a558a6a14cc2438a5496cf13141334b658a1e2d8e15b82da96c30ad416d4b5f81722d7604e80ce96b71464126849b12920b6a2e7c339069a173c03e4b59898e140a55bc371156d2d5e016807296ab0ca42184b53866e0d32525c5cf14950d261d683488b6f16dc2f14a258b2e17b4219418782b6061c0df42c98592289254bc35d152d2d461b98b3a81cb16042a4842b0b7a01d403980e5000a070a5a7c113025628922e7c5590b9d2d3621583c708622d2c2bcc5790bed15162a285ce969705640b545b78b6e172a5a4c95700e52d1e1b985bc968b00ac0394b438aa6161a5a0c1d30aa6298452b8b3f80162cca59ec3e704792ce62a98b38966300740374585811e08f22b5c42b0b8a15ac2c28b3101cd2cee21585969673012419f807a966f10ac2de4b3583b201fa599c42b037d2cc600781be94af0d1452b4b2f848e12aa11cc23903c90b2616480f6965b0f440bf43bf83220efc0b141b1885210c20d4c1a903612cae1a085969653094c10f4b2783be078411e4b2586ae0db235ec1e90d7904e60298055047904de09c81369647007c0bf4b2180b608f2585cb0b00f500562c18014962b123458a4b1f84ae06d258ec343023e01fa58dc091015a05bc0114b19815a12540574273899209ca56ec42d02b22b7258bc5510b892c4e1a18b12962b095425b40b783362c540c140b1816e0064058442f885e07022a0c9890a82242a56fc1270109169e0938ade858f0b1c2d3482b90562c562a089889627047c03d4b118a8e154c58446078a9e151c2c185530c0d2c3e58485550a9201d2586c54700ed2c2e52280768a0f04fc04243ef8596132c28343bd877a0fba584c1d31495088e2f48222960f07340f64b0586aa0daa575c34515d52c0e1b980ea948703845214b018aa201c257fc5b506012b1e27b8ac695fb022c08080e695f72a8457cc4d308692bde0ac81be95eb0f941834af380a2008a578c4d308652bbe54083089493074c5248aed8b0210ac0e985bd002606fa575c03d14ad2ba655e831d002e0bea56fc11314492b760ee81be95a7015c0e68084956b057c0114aab86e603a254bc35b08ed2a36085802b00ed0f361e683d308ed2a1e27b8532934300d44d04a0394820dcc50180e6946f29041b980eb140700442cb484789d610e2422c02500e118161f2844a81bb0dd430240d581aa037411e43e387c60f02312c0570109187e039800100f918760e981c08c3307645254617823e2a74004807a8c2710a40ec843c8c170f94185460980ae2af2303c07d001606fa302c02b140517e619988468bc70ccc42244ad805e2ad21efc49f07bd0f8624f83e08937126c25644af893612ba255c49b095513c624e84f089e7127427944ef893a13ba181c2e906050c0617483008b670fdc51b420783ea081a104c1f5041108360fa820c85ff0ba417f45a783fa2b4a19ec33d06662b722d0c5b30b4115862d9856088bb184c22e45398c2614e22c2c5a70b0915e62d385788ad7169c2b545598b4e15622dec6190b7915d630c85748b73178c2dc456d8bc615b22f2c61f0c09177e30f861c8bbb187c2f2456f8c4a15ba2d2c5df0b4916de30585b68b2f185c2cb45c38c2e17e22e0c6170bb91176303845c8b7f182422e43318b820cc22dec5bf066116662e183308b2f16f419842238b32088a29cc5970445005629c801494970cfc5254a7f86ae2aaa537c25d151910362068a8694d7128c5354a55894629ba27fc4a509fd09d60fe82748a0f12942834501894a140225cc4a3097112ce25184b28a0b129428240978402025a10fc1fb043d0fc625383f087e7129c1f94a35894e28d21f7c4a707dd058e0ff8162946712a4519436989520da21b5c4a906d50dbe254836e882f105c53f4a0381fa022c54b8076934308f406e8215015917fe092823c879f177c2ff43cb87960f3c23b487d89da10f2026c04d009e08f243cc429087915162d38544908f0c441a6484586260d320d6c4db0711060e021890a82f706b411e401b8306006c0bd4137826e08f219ecadf06760cf450041b1836208f2400c68102961c6a2b2c6190ac915062a085498c3215223ffc7ff100208f20bac175036d20ae0128a5482ef07f40bb45fd89b610ca2f9c025034217be03985a394c607c22c6c4e503921cca2b1c3c302fd09ce0fe82c904e505e626b8a0c80cf019c19989b500ce0cfc199892700ce0cec1998179023a04cc093898111be040c193856282f3019c199817901f6163446e8107021a22e451288ac8b1b03ec0818109021e2baa2c5c5a70b1905e6043806706660ca4423806706660cec0bc89f311be27fc26d820282f3019c43c833315da168c415882d13ee238c03a854f0bbe162c2d281ef03e207340cb819b010a268400b801f00aa014c0bc84d7140e0b7c50145a380ce21e41998aed0652168c19984d509b62b8c4fd45a3840610cc2f785f30c3217f42c485a303de07c40e681970336021442288be90f3021c033833306522ba4423c84710f22b0c43e4ae980ce)) (q (ReplayFast.packedGroup 6 0x16c4081810f129d158e0ab8562987f03e4079811504e1270e5b9807292eb25d4081810f131525d64ba8105138530f608489c292b32564087896c9877041430b4c3986420c22005c263001530de09380f8986b043c081897e98671cd428987309863133c1544b1788522c5a42dc10510b62d3c42f4bbd977a1532617c551131130b62eb838a985711b427147b58f6a1ecc11e4c2980b20d9c1864c278d1e146434e444f894a113a612c21104792fa6197838497af128c2528534971b0ce45e446078c0e01ca59fc0730a9e151c2c18553167d12760878b8c881f127424f843886d3085c5eb421d881e14c2059c36908ca0d545f480b3023208724cfc99f14ea263a611c33717913086171811502a9307e0858a9b89a62a6a60ec29d02a92f0e19d8bc297c32f842a74c0f866e303a60dcb491705306613e81ee982f104422a4a2f866a28ba60ac3411785304e0e4871e982304cc0424421888a111c2104c0f885210ea606c361023a2a42605c2150161302626d8434980f0ecc1a8438989b6041c1c442e7810e2122161c2c305cd301616181e498070d5451980ac8017002c5b84c01858a14125ffcb370b912ff61f6830c97f7066c4d443c182c20f025fcc4db17ef10a42194bf589f613325f9c4eb08a12fc61b98b7a847308d411c4bef8bda00145308b3297db07ec0ff817e843705cc12882a104352fae1a68941928207b25f4c02f01ae023c05741178356069411e40f7822e03da5f3c21703912f965e285c695ff171c0008afe97c710ac57b4be1879e2f52198c373020e0cc259ec321095a2cf41854bd5885a2f5209ec13d03c218925efca7f00452f762148a2497b7078409e808482f7069c0bd4bd9954216225ebc091022e2a725eac1d508752f4e2e18586830307ec0ff818097a30dcc0828388979f1294254813307512f3625384a900ae0c325e5c12701e92f265a4834c978f129c1864bc5866a2f0e1ba859696570dc42168b2a93030dcc1b88980978317241a84bbf8b922e425dec5d7156d2eae5b98070818712a4061823c90fb0d0443e4a4d80e629340de461f8672187a073c10501cd2d7e1228b5e8c07091c30144f9876e13e2008c0130021037e01780de816700bc0594b8b848e2eaa531c2bb14c50fee1fd8b8a96cf0aec5b34bb982562b6a58dc13d059a021205fc0bf152529fe2548a7e94df1224537421988ee08640c04a9186e20e621cdca9107352c0e01a8bb883ef04140fb41f9805e024406d811300de02b41288b1b036907de0fc81f716052a2e545844897770ecc1a74bb9842e2ad406a8a9c851b0f4455641f583ee07d408784db05190c061998313060109a608a8269025203c25dbc12b022a03ca5dac37116ed097e12f84b69767171c2a985c90b02074c59fcb3f172d00fe01f85a905b50d2619a834887bf0f7c2f1419f8052067a5d8c0290336018a0b5c00b02d52d3617483710676165a0cfc19f1699291e0e98a46858f0a5c16346039756180c5974ab580b62ad226ec4c109b92ebe07e810111ed2ca624a80a9165114e615d8538975b120c1054bab88fe08225d4c48709652e9e2608266974b12f42784ba3839206022efc4dd0bbe183a2b4c3450ad12d6e039854f152b2abc2e8447b88f62d6a073c37301ce2a5403a4a63898a13c229cc4c5072613c212ac48d14c5011e02280470a71087e12a821e94c7095425c407783de298c03b4ba1891629b227cc4f9026a0e9a525ca4b0bf109260f6824903dd2e7e0878074865705645294041867200f40d08317065500fe01f8040973b015c0114b9b83a62d0e5cb8b4303d92e660e981ec96d310b45b4406380860c4c03185e284a7094c10d443f80ae173421f83cf065e10e22b4c56900f92b96572838882fb005c0be45698aae0f3c21e401f803e29e4185454580a20c2a031c54500c50cae1a685451215060e18985e30a8a060a0e1c1d901d7299403a40118656004419680eb04ca15a42c181c281d7099408380ea824b024c09280f28c17015c30540b3811e035c05940e7820a039a52fca5f00e92e5e0e9807c972b2dcc546443f8b9a171c1e785c107360e5c08e8361010a0c340e683d7087d2e4e0a3808497230eb419a834e971f00cc17d4b8d89b610a454d4b8b830a2dd24d0c15f134113ce15f84f296eb0eec1f04b5d853a1392590c05707d20c2a2ccc337069d159e31384f0866310ac13283310b32159c2c180eb001e2dc21efc28f0861061e0c383de8603010c1804b0183a62aea2edc3891602176a1c3c49106bd08861c3807481a709145ae40cd81a60884066405980b22c8209dc13b01f10106020853e8e23015c184470f802e2c8a385c02102fd029e19f8b748143029c05080228ce319c4385866f04f219ca385c67104f609fc382470383f61c445c5870b050619ba338c6710e060a143874b8b8e220a0413f86808e2307f40fd87110e060a2c338471b97161c6c38582790e212e2e5c5870f05021c125c5c27d050e1c0a5c4c33900f9185e52085530686185a5c3c5490b920d3222dc0c100450af654f849d057a2db422d853e970b06840ce886a965f11fc5974b8386660d325c0c4a7094a11225bfc0590615173e18b803d0b9d2a7601a80ac862b2a745bf831510ed2dfe4e28a9d86220c5c4394a3f947e2a722c2c035016202bc0fd858496fb01340374b7b8852) (ReplayFast.packedGroup 6 0x7f40fd827d050e1b32020c457007f00fc3ee87cd03a606fc0208809161215542a48581106e0a3e620807280830bfc02087cd051e06fe0e98837067210ac4648005000206fc51e8b88851f209c0e98ac90fe600c45794041807e0bfc02087c70f4a1f543dc81d30b9d010641b803f05fe010441384d115761eba020c2ff007e01043d987df004a0d4a020c2ff007e089411781b900821e9c154847280830c5c4c480250082153c5e4828f155e2d52297c3170b6511ce52785ed0bee154c530855107bf291c03943d583a6293c5ec81ec85530f0c117822d044a08c43da83c705521ea2147c3c30fbe0f1c15487d8840b1e943e287d30f7a0ba45f285e2807f0bfc41b84590a12021c2398467040a00fc1e183d500722e7455f803b051e1f1c3d287c508560f7a147c52f0f5a1ebc527828f0bf114be0d0882b10120c5c2a0403f840a089411781b9007e0aa601c8bec807f089411781b903e607f40fd852f038e1ae435f86b7078e1fcc3d487bf0f422aec18b85f303a215041208279007d0816112822f037207f40fd87b30faa209c01289890856152456285c9099e178c40a8b9d007200dc29781c7134e1fa42f786b7040a0b4c15488028a5f31dc117822d044a08c43da819d0f510bfe29782fe897f0ce45d9834c85ff0bfc04443538672232217fc837086e182440c83f503e616fc3e2879f0f4a0ba41998043062616dc2f1842b0b92171c1ef8aa10b022cdc2da81870776174425f82ff0bce12041a985e48b7f1ec44c485490b92178c40745b3804a2f22297c52f035e2c0a2d8c28f069d14be53a80330b6220dc043852f0a9e151c2c185530fba2c243f881d317c516c641b87c50f7e30f43dc856983a6315c584452f83f608045ab87e289a3074c3ed43838f0a142c3c3432d8d2a0cb434e437f858a140a0c6c18d07060dfc396438387060e04390437f86fe1c9222eca9f14c5100e28b850d0d490bae3118a6285830b0417543fd98e628621fbc5110d4d0f8634b86990a161a6a1bec05b17f90cb628b869e81ff03fc19685b1021625ca196c0ff11510bb625184a50a5d0b062d982c10ee903fe17680ff114e041c45840ff81fe22f2176c1090b610bae3b9878f07fa1e42160c4030f2907de1fb86f70f2107761608270831b19e4340837d0ced06260c6818883b7131454f81d516d905e62698ab680f70ce45d9834e807b01ec01e833706660ce44df89b10c12246a01ec5490b9215342eb854f155e151c01e85d080f7041403a403d807a2d444de403d937a134426c83ad07660eac0828007065a0ba4176800d05d601c42a78547079e29045018a3703ee0d3408e807b07ea00f44df87fd08ba16fc31385e914c621e421c81db07c101ee4e089b9154e26ec4df87fd062e11744388627010e298c48d81dd0ad100f61d689b9136229d40828871108a0c742a3860b0aa6246c01e807b023a2b6c4e083b302f22f420c4c189004510161d78b7682db28ec03a416982da00140b443ff8e8e09e43af43f787fe1bcc1fb86f487ff10141ff878e860b29fc0118305018a0dba5a5c233044e06ca2bccb4b0af2293a226c12f026a045a1f8c44d0892064c1f84c5196f631425e1c1e1010926de0fd8251047905e60bc89bd09a626da0bcc4d502f125264a48b2e8d8f0acc15886c694e72f0c5398c750ecd3206019831f00a201ba63bc19b0342269a5e1c4eb18ed2cfe2898b3e89bb0a0426e4b2d84962d82592c2e91785184e1a28612859302441644b0380722cb204ec485013903060608b2495db0464581443f868210fa2b5c03307a206bc17d801b16522b42040c1d30686047c576856b0aaa00340404b3d80a22cf263fc429068210ea5bcc2210a9e15241ac8aaf0b922de2523c001000a291a577c31f00a206bc1e88ad115de2e3a63ecc6718d511c623883d495472a8c30c4a8b9516078a5bfc1d915912cd61a28b34960b2dfc5824c7b888a0b342804c7998ea29ca63bca7318ee31d62898c7498ef142c3b24c758a321e6a59fc50b0a221d7a543c23108ea0daa161c257058523260e98b3e8b27154c52b420d876e2a1a059c0b306dd082e10581110ada164a04ec245013a083245ac3b1143122a646488a9020222d2639cc7314220eb44f84c73875e0ec44f34a19943227a41d98a08964700c4591806e812f0d5c060809698e3122c25b4c6f805a2e322dbc5b7060103962a48073000e0392636c11d15b531ae02b830a98d307f41008127022603c2633c3d717a931965a985c917921604631c00514a5296e0178a5a83ff04cc312403583fe07ec01a817e98c3066c5344b9d83fe08045ce47e3968a01d43f180fb14b5317e0fe8201024e04540784c5d8b0e07b20acc1590336294c0ea857f03d9316e0cd87f6976b0eb45da4c598b92171c2a485530c3d0a1614286cc98af28f45f14063804e06840314c558f6e066c3fc4a4b83a6292a39fc28704fa1cfa629c32f0715005600a8b7098a3171c2cc4b399672151a596c1ff03f62cb2579c1ff04022bca61ec04b1879137624184dc947728ec0d84c4f862e23b2626c31714152f7e02b8711003e2f7a625c00d16f531261e1835905f503de048826d01ed311e1af8aac82cf059c0d84c45804a308a621cbf10b8d31060028b328ac7158c5994c3d80662afa4b9c0fd12e525664ac810b1879253e59585c68b63))) (q (q (ReplayFast.packedGroup 6 0x3d41f5845509962a14280840f05f62e842488536881f103c247853688f7050c1d34475822a11ce09580f488cf1cc439a85110e510ef653c83bd02fd116e1a18371149100fe01f81d90002299a207c489079612e2200c31d15e90f2655085d50766134c5f48af080ff01fc5fb43c18992139a1d1c1850802068a1cacb8700e904465d381110ada167a1bcc19b173504e609c808486db096425b42bb89a60ecc15d430783a62324215800500022962040c37501010bfe1d985b115f10bae19c89c2857724344e142b98f061e1428c875a84d711dc13582aa85531104298400d8aa610a42cb800d14ad0a2e25484a7060d0a165b98b5684ff1e2c3c685190ec109ee1f483c081fb03f4085898684eb08cc11381b884cf0acc23d425f84ea0aaa126c051064201ba120c581065508be1898025183502de18980b6843300e41e6821882eb1c7c0ba86e880b7016c1f6830a845b0ddc5fb422597c201ca10fc42b0bf908266318072840b0d6c05741fd849a11f45af855d151d034e245825e813b02742ae80d2831300cc0c48ad083f70adc28a80cf09e22a7c2ad40d1817603420f9c48d043d0316062845a83d70cdc5dd41e786720cdc451418388520d142e2418187ae303a09dc1fd040204ea0b6c14b0ec9059e0fe8201186d050656e8a3d15d501a621484310bda17dc2a9855114ae0004039406194762622020ca65131100fe0ec8345168500d640c8035032e00fc117822508ae115460b8415083a01040d9806900c231ac3d880390302059c63481410391059e3f281830f75050641b842b08ea08c408c836d02da133c292851f08660e8c2fb8c2f0409018641b846708ea07ec1008141155a00e40c08abf00760d7c0e4842b155202b40b680c9099e10cc2f8854300c200943e641418f6e1e9c0ec81eb18b901a604c822f006a089401f8455082a107402081b308ce11d46234041806601a455f4035807e010401a881908ae1154284814102ce30f441b87e106721f5c01588c882cf021c117822d03ce059c2f685f714c215440f9407f866e10a42f685c3081e17dc2c5855303b2184c52b807f03de092415b8c4b072a011c261856683e72c0c5a287bf15ba1ee20b3c83703e606c45fb83c30412059c5a2854f0a8e2ae41e7858304820cac3ec4241866e10a4207855303b2184c52b807f03de092425e82b718960e54023856682cf20dc0fd87b903b21efc0b381c70dfd08260188bec83d72d0441b41db877607162f385dd0791050601f845500822c0c62d87b082270b5c0f7403d8092164a01ac819008200fc22b84550fce20dc117822d044a08c401a814101f6046408988050ffe1f0c3f6803d00ea255c2cc4141806a2c0c0df814118a906fe0fd820114b5050641b81bf02da133c0a08bf6837f1fbc0cd87aa82db07f40fd82e3055505062fb85510f9a2d5c3fb4035806a20dc41d87d708562b0a01ac46f08ce20dc13b84e703fa07ec0a087cf037e03ec0b683c3006a072c0a5871a837f11bc233827709ce06fa0a0c837085211bc233827709ce136c2fe85ed158605040dfcb0303961c0a0a0c83702261ef45f886371606072a020c041007e206422a83f5038a076c13b81bf02ca072c0fe81fb0d721adc13c82810d7609fc0a041bf841203ec41b8429037e2c0c3df41bf906e01d42a78aaf157210cc0df81f083b707ac0ed81d504132c0c3fc41db83d60824171811903b620dc0fe81fb02ca07543eb87eb038e00ac6188ac48413075440241eb83d6082458187ee841307ac284822f045a0b8c0f281fd03f61b2435a86c70d8a090415282db0d9616b42418591041107ae117822d02ca07940e386b483b710ac41b41c587ea20dc0ed842b0389076e0fe81fb04f62a0c295814103b60a04141866083b707f40fd86cd0516198a0e2c3f50a1207f40fd8285038a1b5436686630a4214ac293852d0dba1b6436d86d7097a11fc59783810bbd071614283f5106e142401f82ff08e6076c15481c505720aec0f585890b02099c37185210df5099e57b860283b7142426785270a3e148c219862d0dce1b8c2f68b67165e2f1417541c5850a00fc17f847307ea14240fe81fb0552099c1238b2f0c061834307858f03b61aec37282ab0389076e284803f05c6148440281db0dfa071436141db83b60cac2bf81ea84cf142401f86e30c5e0de437c82e30a42186c26088050df62a7c0ed8267174a07ac60a8586855307f40fd852b055111ce1fa850903fa07ec2ce85a10c22188459783790a56148c15443798dc6149c28486e30cd61be429684dd07021bb217fc1fb0d9e0b8c1bc8804850b0fd40fe81fb05a60a1436682ff05510de6117822d03f607540f286c485ff0ac428485230da2093416d85ad0c2212ba142c2d307ea20dc2848241050a0ac416d85ad0b521644308859b153e2cbc17f84cf0a3e148c219862f0df617b45b38bc514c50bfe41b803f045e08b4112823103fa07ec1558805066e1ffc17f84c1175a071413381010cbd0bfe318866d0df22f7429483790ddd0716241820902ca0712142c2d303fa07ec1fa828505530aac3fd42858482142428f85230dba1b644a48b6284f707f40fd82a904f60a12154c1fd03f6198413c866284ff14ac29186e4828314240fe81fb0a42149c29686fd0db61b4c37c86ef04fe2cbc336860d02822a7c29c86ac837f) (ReplayFast.packedGroup 6 0x21ec63b819d10c5012e031822f009621fc0508377017d0286025887f014202fc031888708562b0c05b40a1809621fc05f804b06660ba405085c910ae2eec215849511122b8c44040a1817e018c19982e9014102fe0258884816f018c05f80b702ca0ccc10481d50b1217242fd8879181e07b412481ef0b320f740d185150afa2d8a05fc31107b202fa050c54900ea2d14002404b816e012c0d780310142036c191806f07a205f45f38b228157085c08c8a9c8097018c02580a106660c1c1998063009602ac04c82e9019e00142e440cf8bf20f2a055c33300c60e541888087161e24da050c0ab0096018c19980a10216021c052c3071265028605080a4817f018c19984b6800b152403980050b022a842e88b7105060442055c063161e018c03a854f155e151c04380a50056134403140a5810e2412050c04b08fe018a025c04b086e20dc05b803100c60bf405f8323035e0f440528b8f019e09ac050870f042e085459480ab16fa0b244ba80750a8e154c30c8938819f012c03180cf010e061c30c82090aa902fe1f980be830f241c085893e819f012c05b805d00c6059419982e918ca10b40ea80750a9e151c2a48ab9079e160c2cb85c903da09240f78bd5087a2da42cc83a30a2a0e3c22e857a817f012c031833318c9012e05f804b016e018c13682e7042e061c06742e7937a043c50640cf819e018c05b810501b60da4525898c84db02fc025804900c60ccc136896d00562e5c522807284db018c085896a837b0f440d78ae10601061e1e88323035e09b205fc063161e012e5108063016e02fc0de81870602012c49c41bd937a043c0de418780c601d42a485c90bf2021c4a240bf816e061c1e88323035e02fc10b826d81b62c8a05fc323016e0f445c78359035e018c19982fd12d600ac13680710a92172449c8a0d00962ed45dd8ad1142a288c05f845315aa13dc04183a8830f018c05b83f3030e09b41bd8a0d020a036c1b48087121d09b608581bd810e24fa0c3c06306660e52076c0db06d1033e5258a2880c7033c03180ed11de0fd421b80b702ca061c47440cf91de033c1bb88e8819f0b9c44c4063837a23a405b88ef01da10dc0b281870a420ccc47785e30b8e16d45b785cb0a86173455c85c90b6e127c0d0806307b6019405d80c9016e0ccc17480cf115e10ac1b48b47117506f60de8a4b11d906f629081bd01da0cc419982e9069a1724550826d010e10ac24a8af1168e139c44e426d869a1724136883c837b149c45040cf866607b40f882b30496033c2ad853f037a1f02136caa1085609b45788ae310a50cc644d808710950c4e1b9838881db03b4478426d909616f442640ed91d203b44778377113103b6076831305cd03b6043852505d203b4136833316a6171c2da8b6f06c217341e7850084db0cc447541c1822a09b407a40ed96a617242c08aa10852212c0768bf9107e210c093811503aa13740e0452591ee1494293c08710a1149619983130bc617342e383cf0b6a2dbc1b0850105d22cac47d4521862223b228fc0190e151406099842d03aa10f427583a889e30b3c5e144e7914a2ee4449433185d20cc447440c79486031a26ec26301e9130e07e8baa897b283c1d68a16892b16f45df432b96ae153c2c1832a841315242c082088907136c6298ac2879312541af40b78792130c25e8b570a9e2abc2a380b7005a021c19982e910fe120c44244bd810e0ccc25e88648793130c1e48915005a2d5c2a78547155e134619982e9126624e4241c4831385132e5c8893289870f2444c808711822ec442444838856120c2e844bd862616ca256cb9512a90f261e4847f13522c445ab447f86660c1a1e4c3c9118615a447b43c986ee23ba17fc3b3069e172417f83c9089f0f0c25e4377809210ac1998a4900f62c241bb8aa487e70c4450d43e386e20eb45728b908797021c49b437b810e241a132c04904c90d266058584830f061c2f14331929e0d22180c1c908fd061e2e4842b1542293c2e884d90b8e16d42e48581030e0c02135c04b014109060ea8b3282c30064598415f877e008a06bc2410b3102a65bc8074814b129c251842481430c8c01981af00de0f445c780a5095a02841ae835b01ae02a40af816100360fcc0e48423084a115c251852b0a4609ac11e41d188562f8c5158a388223160455085d101ca2cdc5998b7106f6074408840cd8ac20332132ca3f1625003e0e9800e837b0c440de40ed98862d4a007c26506ea047c58e85550aca160400780ec837b0d342e48aa1043d003e00781bc82d30f1c0ce81688023004419843bb87960f8a0e2c4a7089d061e1dd81c5030d06b608781ac82d310d40b4828703e113065e981ec897b0d645c7419591de01ec44c41918322065401144b9862e0d42116c22d16f50aa61548536896f2e0c57f8c1a848309042e4406d80da06e224dc3731491120e1bb8596849f093c24d42318462120a122c245151d12be028830889430b4c63c448d8a1222d2244c02b183d120e1158c2888ff0c8c2b5447d8856289204ec0b9013911ee12e8a50881f05140424229845212821f5c33f060d0d5e5b98074819702e406542cb80a230e2100c8b9115a040446e40e182a2036c0708135074e0e941658097029203d2070c88f0402007406d80e10066290c23d81490286053c1d280c1012e0d5c185805b07ce)) (q (ReplayFast.packedGroup 6 0x26242a78ab9155e012c4e989a3033607b40e681fb0c0a01a20fdc8330c1231ac3128a0f07ce04c40968bf7099e07ea10fc21f11061344432421f866a00944e183ad043d004e00980e90142012c14588cd009621cc19a80251386097e1d689d2849f0eb443f4069866a26240128549138612f42e480690995004e07480a10026012c466804b066a21cc0128bc9062a275a009c0e901420cd412783ab069e097c009884b11ea06842e68ab9176607b4135889a80270cd41d5834f0b920dc42c08b3700262ccc044826b828e2b4a12fc335000b0d3c2e48549168a01d40028072849f03a412780a0800b001c002424f866a097c12788e884bf0cd410f824f875a0dc45c8863917fd087e19a887f004a31345e440b798ee02da0bac355095d03a607489ec82e7043c0858105137a259c076898281d30e0443b88db01420d041c0826b13d606840ba824f136a17cc4c48abb05a6151c0e68a41043e02244da80570c4a0d34283811d0962061c4bf867d0cd203a40b9826304f1087e4c4854f155e087a127c08910ee27ac12788da84b7015c5c986250286194a127c0570be6262455d82d30a9e07345578b930c4a0d34283813113e2174426785370a66093c12a83ef0555093e29b853304aa13d412f40b594fe300c05a417586820e041358175064a0e64609417593d600e413b8325073221dc0d086e9082e1ddc37481650e3e05d40b9877305821d141e2818f1716096c2c786510c1e093a135c3410702018c0db83fa835b043c0d640b386de08ac059419186122b3c53f819104d60d5422d8b8e84d728cc1354221821e08820d6ca5f0359116e23284708847012446e845b112d0ffe29088dc87330c544f542a7854e0ffa145c08904730c7414583d1155a060411c87108683236c21183810142149404489890a8e17042a783cf155e0c743888c6b0c120d841eb89ef00ae0d042148bf718fe10e426781cd09d618941a6840f17260474258853307fa0e62292c38110ed108e46d838110ee26242a389c50142108c4f34521860e24a2280c8970ad222fa21dc8171036249c02289ee86170144191841306150b26489892f05922d5a11bc237060d0e0646d80a1010e0e04493442388562d320d1c10503450e061a1830685930d0458b40a191d627a416480a10702220401281850bea2f221fdc1c70d810e0618b8880859327a450a8087045b24d419c830711d502860508a12830b0b244c44181863a0f945828400814328540c289e9030208b418e893511d601a450b83e500b60282116c31d00ae18243888bcd04590c860f68bd3181d08b611c88eb045a285a11cca8707a22ab41aa836b045608d40968239027108b621483370642282444089a5004a26240cd8ac50a9e151c5348381155e08b40e685070c550c8614289c3004a21a20c0ca1513d206140438181126901a601f819700d1060653a8321030206bc50b88eb00d3076403483c308460f5c60785fb0c0215242ac861e8303269450b81d911d62d5c034803f0a9e0f0c0cb83cf0302108a0c2c18513d1088e0ec8c0e830b012c4ea4045885207641a28069007e295c3098619166a092421d818507f6011415f822289db160c55c842b09ba074c60c861c830715640c144e7843e17dc2c58acc89bb10ac2e881d317de2b12055c0db015513461e3819d005a15e2261c997050a235a25cc15314e510fe1dc8466873b0754104886e85cf015c27683350762171c173843f0b8207341eb8625073a0c3225bc2090bf512c64c0837512fd0b9e02b83b1068213b42e685c7087e0f3c2e083d710fa0c3419782e6895312ec53942eb805a0baa24fc3fd0772100a136c04b04d9121606184850a3a14543cc448581861d9c288876281eb045407a445d8eaa1ddc289877a86670ff41dc80c285db023c055426588ba127c07e895c803729ac00d40cb8496032a122c33304c908ee242824483f70bb42584189849607ea027c04f0311071611d81c4846f09944e483431239078e1dc8694838b08dc0f181c4893f117408280fd129501b612b806c892b00945a443c98a3e028c1e4447f8a3e2a7222ec8cf1156040445b443d80a20f6c02d8a4300dd0e0e1c1878280372a24538801a81e7049c07944038f0e1e14287875a87ff19c44da43cb821a26d2140c3cb0e9a1d0c140876480b3016c02c42798d1e1a2413c8686813b191c38386af013a1c821fbc097004504a6094805883d31a3c33481e90d090fce396872b0a321c521f0c3e108060fdc35143dd8042268213fc27f167e1e24287875c87b712a45e343d9943e0ecc505427d84fa0ffc3a7427d84fa0a1c140874a84fb1cf413e874087971cfc3a482790ea1061e0c389b4821b0f2c46e810d11590f2e087810912c5061e61a818711b90e8e27b83b70a69030e3c387830a261d6a02cc0c300b20c221bbc3770dbd0b3e1678b588737098c23a438f8a120ee21c4c66d0a36199a1bbc6ef0a1e1bc21b4c1cd17250d3602b8ade869700ac2614331866a0e6c1a5431186520d3a173c361072d041e08386168593255c25c400980122c2a141c339113109b61d889d484d732040da822b06d5099619a8339124502de05b884e845f00b401589528347099430b80031619061e08388b882fb2c440394111826a2b62067c087124d02fe1528c1c816f31dc0ce884081432a2c225406398ee) (ReplayFast.packedGroup 6 0x4d40d48acf07ae24140bb893a835301441ed80870fba0b520bbc3370056089209ac04b010e247a022c3e70352290c640403f90260112004c047002600fc0048a2311e6021c185893c825f0b8416e823c80ff012c4ee4009823206fc06d83b705c62f5c0aa812f026a012c004817700fe277a0bbc04b01b60edc08c82e302aa04d40978bd7037e01fc04388cf02070c2c490400981b60edc08c82e302aa04d4097811d17ae06fc5a78087001201fe028831f19022cf418483a114a9002602588cd0096247c0258339061a000e08280e70006002201fc047007e27045088a23062623ca01fc04700262d3c06d8087009601fc01f8837137a277c4c588f7107224fc640810305aa065c0e18a2c807f01fc023804b0026036c043803f0fa21f3c44d88cf159e320416a83d7032e23e40ec8320807f01fc009817701b632040cb805107b6021c4998833007e0b545074177808e012c03f80871242019c183407f808e004c03f8837137a0edc5a780db039e014418f8acf19020c241ed818f06ce0b5416f84f9035228d456b817680ff011c009829f118e136c10f805107b6021c3e688990f960b5403f88f0853f011c00980db06260a7c640819700a20f6c043891b0ff600fc16a89be8627136c5cf810f1586153c2a68329065e2abc2eb839507163024187844e808b01144f0430d921222dc4bd830b86720c1a140c309003e0fda0bbc5330a6e05dc12a82808257266c082897080d70edc5db812b184201ac07042d5876e0c7c16a805b0222290a023c04711b50b6e0c38b4f07950b5653a84f700a20edc18f8c810612016c52a836705bd011e4f88087124e011c06f89ee857f0c2c20b42b38a8e154c2a783cf1572273c403880b0089083604381f5936a043c1598074808f011c4f341ef80ea13b42a740cf977227144be892702060afa023c01309ee0edc0678a75008e0b8c1d1820d14aa13845368c80808f27b40438927136a004c5dc8187071a01d42a785470a9a2ae42d285530bae07d40e9881b12fa0c4c1da8ac303de09242f0832905aa011a067cbb9010e033c49689cd1306041458740cf819e0fac4e242bf98da02ca144c1d90aaa155c5508ab917ee0a240f742b3856628144e783eb125d0af61598074856f2a8c5fc42b38a8e154c2a78aaf17f224b430c89cc855b27dc4e38929067e0ffa14fc04b1361092e02589da8413012c4eb40df83b20d1421682090c0e155412540c7925e26144fc8c3b140102ce59c8074809f014418f803302d6085c05a8308809b046406d80ed012202cc13480df009e01342ff80c685170c3c1eb8c6a84f32ae41e785530089071601881c504d7045c21e4267838e0ab2023c04700f9096e28088ca8497000452b407b84be01ea110c0db12c1060e0c1861883f70eb40ca40e99266283c4188835008901e6191828d06b206bc1e8804b13be23541d6837116ee257c06d8b23042e08844de401380f2004c07481cf8096276206bca1b062e2212050c29f01e101e603c81cf14ea2bbc0748013014207ec47b88c511fe0eb406b41fb95de29d45068335075a2e4414285c9041226ba0e7c07901d2004c05088ef141a0eb419a8193869e2e542e48549173e26f40b5831f017904862e385530b9216042a483df128d02f61a785c70aa617242c0854900a20c2453f80ab07be0dea03cc0e90142004c133807901120cd44778285017a08e443540bd892a0d3a05dc549131101e6044801301d201e413380a1066a0d3c2e485cd0a922ae415f8057137a2e7c42888fd034207240f683690e5101e60448057179a09dc13380e9002620dc0508335069e17242e68549157201e404c8037023202f410b80b5057e1c441868371061e02ec0e68121032e07b2090c193006e0ef40f080d506920bd423f40bd836e0a2c3758151028e054c32286ab0dc202e4125855f165901e607480a1066a099c1a785c70b8217341e78ab90b9216042a48277002623bc14280bd00720afc0fd830f00f102f625689ac80f30dc419a834f0b8e17042e683cf157217242c0854900ae01e413c830d07ae2f5405d81cd03de09240e78397066202f415a8b610b5215bc090825b00ea23ba12dcbaf020a22ca0e7c2b704d62d8a05dc335069e17341e78057061a0f5c5ea825b081e2e4c312875b0efe1cec08e82b304960b6c05d81cf06620af42d4427986e2015c1b08a7f15220e5c011811d02ae1894529827883f70cd46358c6703f50afe47b8989111907ee3888361066a0dc40fd8a91072e09e60e68278851731dc5c2889084f30afc0f7824916c209ae2d48a9f09de1314217426781d2004c050819d875a28320b4c07b122101a65ab854f0aee2abc0ce8ac9078e05a40f8843504ce1022003c335075a0dc45c889c30b92001c59b4013814203a40348012843f012c4664069810e01a40ca8069075a23a2002c335000a0646025825e82d70c7c0288033032101a619a8005010e0cd41d680a48027004c03488f2816f0f1c0b58a5c80d303a400980a111120cd401283fd1385004e07480a1002601a4424804b119a02dc18e8335118223a40cd83ad172217342e38ab90b8207b40e6808903f71c446068624816f06dc05b83fa80d3087c034804b066a093c142834f13862184433800706e2314443686090c0a21540e68c5880d3087c19a802513860eb41d58bc9061e)))) (q (q (q (ReplayFast.packedGroup 6 0x65c03388e300ea153c55c810903d9019e028831f01b62b440cb805b14ea07e40c3800908b226d401a81ef11ba22e426d8067014e02ce1e183d4814f0dcc02883db063e00cc17d83590716174c083811711bd019e53a88e1063e014406d8ad103b2016c0fc818700122b3c220845902d6072c45f8b1f076e0f1c1d38531027e29f433d400180ce02cc00080a6807f064449a40018096073c4d8804b119a012c18980d113c200fc00080750512295a059c0b3125202cc033820d112d02ce03380b3138e07d446540b380ce26d405988e511ba0adc47140b3936a02cc4fb8a05021e0af2059c9b503ea208c40f89f90c3202cc144807480cf019c08180a7819e2264025892506262482033c103014e002403384530255033619180cc8257012c191812b0646012c066819313ca277c5dd8957173d064e191830b0199040e4938103014e06b4004845311ba06f40c941ad820626d408680a7064600cc0d64103814e040c4da800908a6239c16b88e309ce2372081c0a7136a002422983230066040c0c381ad80ea15342eb854f155e279c0d289ec82072d3c1fe89e713da27a41b881ac814f00240538454819f012c48c40a7814e087c46d80a7814e012c0678919061626f2067c04b13b2012c1898102814f0ab44da800908b227b44f58927138a033c05389e8834b043c6048c490905033602588d9019a23520c9c9b509ca238c47383cb0396136c16b8800825726cc4e082ff137904861898b9f0a9e152455c85c917222e644a140478096011a08bc44d15b500c602883db006209aa07bc0db01ed04260e9892c81d302cc5ab400d86722e441b8800d0b8d0346039803f8a8e154c2a783cf1572204401f89de808f248402589e1008e264a065c3e311d5030e1be8a7f156900be01780db049902ce2a782790a8d029e1b8833f0092043c0d680750166153c2a38391155e16d41818c0907f2029a015c02b021201da04dc22f16ae01c44cd810b12a5011e637830f003d00b65ab812a801300b4043893911de0024016809b008e20dc506833901a2030c19c834f0b9a2ae42e485490196021c5cf89bd01d2037c09040e98a120c7c074805106120d9c1ed808700b60714097822709fa12ec24281511902065c5cc40d1801200b4023809b0186142418f80cb01d2064c50640cb91de021c49c80c305d626a2061c3b3141902e61d983b1144d026e023802d039d011e4f6802d8012011c01684d3010e013e499830b11d100b60e182770012142401680cb008e059402e808701720c7c04d8ba901a2013c06d8151029e081c0618b8f098e0f4c271404f80a232040cb81a50442085c1768119009e02c40df849107b6138c08b812f089a132426382d1039a07b42c48ab915421734188843284430c7c0288207171e0f4c0b8830909c629fc04b84c908e9081e2488a7709c503461d9893309ba23a204dc04b01361de41d98347014a23a205cc0470096021c05c40cb864603a205cc91f09ba233204dc5090f0a01bc1dc814702a6054435987650cb202e416c80d1162a1d2404d82070aba032a068c38d09720e7c3c080d109d20d8a0e1c0090a121632023c087008e133c0e140478012011c043802d0a12070c2698821104a24a415683ff00a20c7c1a1834501d2151418489f313f20fb41b381c5025e089c27e84a88387236c26e892681d306bc1e8828d084e2c540698b22808f142427289b509aa0b5c3b2804702a60b6c1fe87848123225c465842311bd00b601688c1005a024400480e9010e23a418f828305fd03a60168091001203a418783230096233c4698c07078e2bec2e440e9805a024400480cd8096233c04380cc805b0024048802d010e03a4185891681d303a418f80870012024401682ff06722452074c009012200b4034c04b132100b601682bb0096274c04380e9063e29d403440e996ae151c2a9854f079e2ae401682bb01d101a601682bb0a8a0f5c5ab854f0a762ae40348a0a82ef0ce419a889c819b012c17f8339112902464f38009012203340488009017e236a066c32311b62a342a7899913d62abc1e38af8817f05b454683590a9e2e3c55783c315f1024611080cd001205dc4b084d30066142408c809103860c7c269811911b6021c05f41c38066142438f877916ba0a8c05680b102c20d7427184c708f61172066c22112c200cc004817709a6142408c809103860bf406688da83b300cc15f40cd80ba25f418c81050b76033432041c3801205dc08c850909a600cc048808704b6021c26980be8353134c0168b57158a153c2a6832f155e175c1c2844f15f102fe49389c5133225f419f802d020a000c1b9869f0cfa04742ed83ab017d05de28489b509aa072c272873282db042c2698a8d091215341978c2c81ef085c23f409182322d3c04880f707fa0ee458c84e30f0903861b8847c80df1a7c0a68784808f05b434f401f83b22d5c5348547032e154c037803b14ad00260048047002606a441b88ef039e288c18f805106120d9c56783d707b6021c16a84f9008a007c070890702ee251a070c0331442286c5bf89a90046045c07081608353011c00480130352087c47988e9010e22640e1831f09f201441848367159e0f5c1ed80330f9a23c402282230bf60a04550806b17f2231a0e1c05107b61f3416a41a9808e021c185893d0026011c004830b010e) (ReplayFast.packedGroup 6 0xe5c0e68bf28023039442f400f875a2202003c3350a5d0016284800388a6004a000c0070006003c10f80030002001c0028087001e238c46588dd112e0ba419f842b0022239c2698af108fa17b41b98a6111720e6c30e4011800e0004001800f119600140438897067e012446e88e300d6126c45c4009886a10cc1e1832f10ea0bea003c003001e02040528003001e2712002c003001e021c00480050096234444a807b11a900160018087001e00241228001000e06bc1e880110096001401f8921172a2402002c009000a0c2c50a40058012001c001800f000a01e2004c003010e003c004809111c500260018087001e001c15680d10012249a008c11901ed002619f80b2800f001c0018009001e0044043804b009d001e001800f00660c8c0438011067a0024025801f01b6001c0c889d4803f00b400f8046805b012c01f82851221007e02581cf005a278c00f8994805b012c12f800d09850026001800f0022021c00488e31196237446f889711ca0ba41b881828013021c0018011001e00b400489270136151c01e85470aa6153c1e78ab908762812016c9cd131e24741598b568013000c00080090022003c191803505d200b4495892d12520dc4164402d805e01340188547005a01d2018c5530c32031a017c499105e20b43fa87a301d1004601780110012000c229800f019900be0018087001e0044122800908a60ff41428068802300240018453010e003c02280090006114c043800f06460fd4000802f0022029c018402f806a01444e2802f13d1014640e804c809f2344467889511aa003446b404591ce238c46588dd11be225c26982e9067e0382018c99f139a271c4e489d1075e06a2008c903125a24a405f89308007002400080110006013c22c821f006a11540188044809f000c008808711d207ec47540038012000c22a400780960164142899280070044001800908b2000401a808d010e0c7c0188051000e285419a819d069602f2003c04f000e0c2c49a4051863e01441848a7f015600cc0838066811b0044040c1cf061604d2001c00100121164001804580a20f6c0224003810e00440258001001211641718081071a0edc5dc84f713a6000c13280750a8e29044ad897918da2bf2001c04b0132036c08c8155023a000c5ab85471482071c186810501ce2aac31d86830cf219cc04684c50311000e025891112de0ce40014081809609144ec822d0322012c142816880b3012c1428b9512a1004600484550022000406588cb010e225c0048459063e01443e480350612238c022803111be29fc06c80ab117208040404045959e0fa4220831f00a20c241718033006a05ac1db8365074e137c08880590552097421e4011810e002422a804501960004004845905c600cc01a8011076e2ee427b8031123a27344e3897709ba04140e984cf00ea03ac298854f032e095455785830ac6293a008c9e9019600240008045006a03644938343060e27dc008898281b300cc07689c500a20c7c184810714fe019e134843c808b03640658001001211641718033006a01141db84f700ce03fc028831f06122b3c1ed83e906ca0efc26f83a70a62008c0a181d902c103fe4e684d1131d019e004845909ee0edc065800105c600cc01a89cb1052014418f8309159e0d941f4811109be019c21e40d981960e340b580d1923a08dc4e640cb814a236a05acb3b1619029604380a481670c1c0b98b0e814f08bc0be40a593da0fac493404593fe27f4268899c805f279c49381a312f9004608f80028003021c000400f94ea0112000c001008a0004007802f001200d453a8459159e11042218011123602cc01881c9113224cc090819701690046008810301a2246a008c051063e036c568819700b629d40fc891b014a05dc44d88a10022224a052c1211265003e000800f008b0c7c0198009006a115422b80a71902036456784a70816011417d82cb09f22a02007c02f0002002401a8a7508b22b3c2208443001e26f418588c6801f003c05980310392029447788e909b602d408380ff0195041e0d5831f00a20c2453f83db00b600cc094817105f605d453b836b046a30fa05ac31f00a20c240198c81087a05440a7814902862a0451982d1031a11941e040a586720c7c01980a5142a25640ce8356814b0ce406780a481672b3c02883db063e0c2402d8a75006605ac0e583b717720d9c1d3811b09f20b7c21e89b703b219c413982a8801f0c7c028805b14ea036c0fc8ad1032e0344081800f016a02cc47740b594ea014418f805b03f22b3c1f483db061200cc17d835b152e0dac11a8a7b099a133c05a88e88167065c05940b580a20c7c06d8ad1159e0c24019830502de02d407d80ca801f04841858a15001e262a081c051063e036c56883db022d034618f805101b62b440ec805b14ea07e4567816b03962c7c0da83b7074e0aa4128813f04e619c2017c001136a00bc44b8929063e00cc49680cf821e01d42a7854d155e175c0d2406783b214c2017c9b500020c7c02882fd00120174033845508ae0fd418085090396029c640802f04a6053c0a4810d0cde19d432f82a70ce60a1c121831b0d0216e429183c10c2a19fc23c84aa814f10445674067936a019c4f680a711b500c618f805106120d9c27c8030814f04340f74067800229d418f805b00a2036c0fc8ad1030e)) (q (ReplayFast.packedGroup 6 0x1ae001896280d3000c4564067800625a2032c00312c1018600189ee80b3000c4f8405380062532028c00312fd013600189ea8097000c4c740498006272a022c003119500fe00189c6807b000c4e2403b80062032018c003133100be0018876805b000c4ce40298006266a00fc003117d004600188e0801f000c493400d8006279a003c8db00070004001804b10e6001c2fa800e800f003c19a80031102000c43f800f0672000c42b800f0652007c0068007000618240ff81cd0022042c5a28ab101d6220c2a484071781004600680030052216c00840298006001c01b8039009900460078329064e00340548006801f003c0068007060e00a2007c04b000621cc0088003001e21fc00f801100060ecc57188888023001c006834f0b9215242c0800300220d340e6828e803f0224025800310e6007c017800c8053000c42b401f8006221a006c8490007000c006801f043e000e04480290006007e29785f50309000e0148317003e000c01d804506a217242e685cb0aca2ae42a188e9005206840f68039173a030c5e681cd0c4a2acc0968131023a015c283834d00520c5c0d08065019200b44578afd117500b601c80c3173a2f3401683dd0692085438882f500622e8a01dc8e903fe07340018029062e06840038beb03da0ca42c48aa115e22b8c4794003803e00e402b80290342000c22a803b17be011400980590a1209d4538850500ea01b40c5806a807707fc01481cd0075007e014803d007e007c022c04511d1007e0148317000e0d4400f88c0808b0eb4475403f886e000c0db8bcd062e0684003838d03fe04f40e681df00a2071c041803508b211142218beb03da1aa428486c304620ca42c484f305be08f455086290d7608fc51c84330a7a230c26d8b6480770c5c0d08beb066e23c2014c03b005200940018045000e00940018353007d00a601d8003189e00a201ec00308aa014201dc003007a00ec0128c23131215242e48a1d06a20f645e48335009100f6029803d000e26242a485c9004a000c62682bb1722287c024cae3142500f602989890a9e0f3c00180490079014e0018c4e808b2e3449b4029800600a4003403b800623b2014c4bf113d007e2e585430b9215d40d08029016d00361048003808a012c466800700a601140308177001a000c1a785c91542171c1f28abd0802060401d836115d20f0c4758899003e0cbc2184061809601140068609119900360308045000e01a40338899001a23a2034c053008a23aa033c04511e10186022804b119a014c11c804500d1011e023870080a7019c022807900a62b1c47488f307660652029c07900a6059402283f50096001c0f388f111322bac2aa80610aad01e6033831d008a001c0ff860918d607341eb83e711e223a460783cf0b9a07ac47984f903c9014e033807b157a00ec03c80451132014c460407b80f2011447888990282230203cc067063a01140ff860918d607341eb800711e22304607819b098101a64788159118101865508581079e0182033c045043d018652785d1090209045ea815b00f5014e19c8378808b014c01280450096001c1a9891e80a7014c003802500e615242e4804507ea012c033826d002601fc22989db03aa0182033c04b15820d3a001c48d00060ff2029c053008a001c012804b15c6277415d89d280a7014c0b2804507ea001c01280730a9217242a783cf155e012c1258133085206c45fb859900c20cdc24083ab03ae01ec42383a680a7014c022800704960094025806918c207344e982bb13ba114c56a4053808a014a030cc6100f9014e00389890a9217242cc83ab00c20f0c622830f0096264463081cd0266304400b805305f62a4c1d24045811201140338609131215242e48a171722283a022c067063a31ac1eb8609000e26242a485c90a9e0f3c5578337085201145fb85990872073426783ab09d614343128013028a01e2033c31d0e22015c00389890a9e160c55c81ff06ca073402281ed032e019c01c83d1051a0f2401181571665019e0ff81cd0c12019a03ec0611312153c5578bf709020f3c55c804b181e07b40cc807a808b01144c4407b83b62dd203cc21d08ad001e00381ce809f0f94229804f0025001e0038884808f1af438a402f896e0122003c089005e011c02b8abd143623bc0038a1480eb004c28483b906662d6415c405980260e3c3754047805e0164023406b9726103c2424051838e31dc0db86c0808f1154009804701720d3c2e480bb00a10166017831d18d60f5c0238059069e17242e68549079e26245ea88fe805f015c0178abd03fe073450d8abb11dd00be0ff81cd005e01ac06b8079066e01d40d08bea80f323fc55d8a3080eb311447e406b807204cc0e6805707a20c7417d8c6b07ce07941138b1b09f2115c6388427032e0e9c1d58a2112821662017c1ff038e01ac017845518ee1b02035c1c703fe0c7463583e703ca2d2c03584f908ad01ae5fd86c080cf23c463089aa80930cdc0248c6480b3067450a405191f6115447f82e7002501261878c7c80570b5c015400f801e0122027c4f708a61122026c85d03a22162024c24f1115011e19b8a2e808b153c2a483cf0b92303c1458b52807f0c5c49b403d862e2872019c0570c4a141c0968143005900c610882ef016100be13a8ae6805b00dc53f820506d5007e2a985c100fa) (ReplayFast.packedGroup 6 0x29cc02e851e80d3002438b81c700261a3c15282a10eca01a40e6806d004a01da036c08909a602ca034c44b018201a4035c14d011501a602b805d081a1c3a033c0670806146c28a879a80cf100c3b3850d0ec90196286875280c3062c02d405d8826063c12e805b80ba06e2025c05d036501260008066808302a407a4037800202f2019c0a9038100be000809080370004036400f800201aa005c00100d1000e032800180ea00f400080fd01a100060688075001e00dc00180eb0016000408c802f017202b406a801a805f000408c800b006e000c07580d1001201d4007803301b60df4053814300370bbc0304001806e000c02b80d100ea003c05b81c90002041406d80ff018209bc33880af01d60024061821501750006000802f000e073455d804c801700dc00180eb01a2002403a800f01da0394062805b060a00cc53f81630172110c2238aed00260724284801b087d000e01b8007000200bc0128075009202941928003034201cc2f98041033e2d6c2a7854b05a602dc02584cf0b06150c08c82171216002c155407580ea0004017800901a20014026882b000d01d600482e9011a003403a80d90676038201dc0b106ed003e01d800e806700cc0074105869a003a079c0f3001d040e278800e81ff103c00740fd8c12003a07bc139001d03be0b3800e81db31ac00740eb973a003a074cc5f001d039e56f800e81cb1c4400740df964e003a06dc625001d035e5e5800e819f182c00740c99726003a062cb21001d0306283800e81772acc0074085810a003a02ac055001d02e60f0800e815b077c00740a9824e003a053c131001d020e041800e80af015c007405380a6029c32d851b0c9d029e28685150c99028e13f80a30a2e144428e876c8147028c28a851b0f39028e3b4850d0ed5028632f867500be18ea04cc7370e72145c3974097817601ec1ba805080cf0244033806d02f201aa045c2b90116146c28b876281171d9428e8796810f003c09b813880fb135c26989bc80c70a4c05040538cae1954287864a80130024007404f89a611f2020c045007e033c052400981a2002400e804115c6013c018814d01e5013e56584fd0266002400e84fb187e2b8c0208030808710ac54d4009801201065718b4f002b005401cc007001a0414055403180860052010c48709c50026004804315c6005602c808d000e003426980d68013002460881df02662f6c043813b177230fc0498bcf0032008404a8b270072005407d80bd08e600c40e38295058e0f340bf825d02f61164020804f14e6111c17782c10099013e03e80670216029a020c3cd092e2ab4192827b08ed00c65ed81331822077c004813b187e024c5e78039002a02f407d8b27012a00845dc808700820abc2718463091e121c10c803108b206dc03186c0806304cc5ed8009187e30440e6860901820ea42108197006229a400340418426083c23b83bb015d00e60a5812f04e211ca00acbcf027630440998bdb001230fc0498b271772077c00a814d022a03bc56583a5016e07242728c7b088e030438d8c6b157a2c544db82f103ee013200ac23f187e025401080190126038c1c6847304e200540e38295058e0f340bf825d02f60164011c459184e1a7a00ac2770ce6197415a804f0ae215cc2c885af16c200542718493070e121c33786770cfe08ec28e863b02a219e200ac673055e1a0458a85190cfd002609984fb15c62b2c0a9814d0082002423981c1099202dc0e480bd0d021a0c33980c90a1e0262004c04109f62b2c0a68153075604cc043802f07522b8c6088097002a008c01c82f3038e002433a8043817203f4029806a802b07340ab8015099e009e003802500e615342eb800d17a202aa00ac46109f62fd413180a30c1202b4059804500d202a41748043004e022c00a40ad804a2932051c459096629cc02c4041808213ec565814d02a22b8c23784691822077c5ed85a7006e01842728a7b17e9010627d8acb029a054c0a88133010e11bc234846d08c200bc1d48ae308d630440e682f705f20bbc1af80ad08b212cc22483f106ce2c9c0518261032e010400340a3842a028c0af40ad83be182454980c1045603140568c7102c605bc2128443084d002618780590062001c0cd898914d2153c2a681cd155e2ae42eb8c1103e2007400b82d7016e2edc055800d011a0364082800881b30164269808c816302c428d85150df9035e17285d081631b9c28686e480772f3401d404f809e048a057c08d0062001c268804c801f013c007408f8a361dc2027c04f000d018605780b1011e3092027c0df00c2013c04640538216041402940d1800e02340688061001a05942148001005e00944c48ac5093a153c26c84d3155e2ae42c181b103aa09041ce8b6904922aec0ae82b10b550346030832b0061013e0038001085600bc006898907d6153c01e8aaf15e201640278b010099007e1e3801e819b2a542ec40cb800200ba064c4d509b601f2063c465185502fe14881dc8007000c1cc40bd80060f2a031c00300c502ee00189808173000c10040b7800626d2059c00311c502ae001897c8153000c45c40a78006239a052c0031399026e00189fe8133000c50340918006259a046c00313d9022600188dc8103000c4fb407f800627d203ec00313f501ee00189f280f3000c46f4075800627a2036c00312c9))) (q (q (ReplayFast.packedGroup 5 0x29bc25a848b00da02cc0088aad003e1e4a023c50908b2011c250808b0756017a021c0430115017e009850900da01bc00e803880a714240368023008a00d43c240458112002403c8371016601b42848457019e0114174833b08f9011e0068197008600ec03680230ebd010e2848034807707c42c485491312032a01ac0090771004e004838f002500c6119818b08961412013c25d096a016c23082330a05004e00685090012004c2ca80a300ce106c22c4013806e02dc009802301960b5c00681970b462112011c00900f20ebc0444013816e0b5c01b8001001a1a3413e821b03e60fca006c5090026002406580d107720ff401180a301161114023800d039200760548009022a0072006c00d0a1203640134023801214241fe83b9002605140a5803108b2008c1c1803700720076019801c8063052c0a28509000200d4006803b05320a440e3803101e20f4428f403b801214241fe83b9006e01f434c40358296002428483fd077200d401b8678806b052c0a280090a120ff41dc8001002600c4395872d0066142c04c801d8b2a13fc28180f1003a040a011c50908b2004c01a814d02a6008a01ac0130116052c196402b80d6008a014c0fb01e600e2009c013028a004c04185090196050c0a3813f015200e40f48459083200a4015805f07121992015c6430c7a146c31f40298d261a2c28d8690802714240148009006a0b34281846106da03440048509005200d40e685950196004c007807b011202045a2802b08562aec2a380b700fe010407e8051164a00fa009c02901a200d422280090a12032c01d806d0b1a017407d8012807703440048509005200d422281cd019600944c4854f1572044c05b801301f600ec021809a8077142401480d1019600d44c4854d0bae11140e6854f1572044c05b801301f605e404640358a1200240148085003a165400080f9006100a600480d10a1200a424f84a304b2052c01a803700720b74074803a806b052c0a980730053032c284803508b21064014814b029e096402980a1038e31c4146405384b2128c01b803905ba00ee07b812501bd00a628483b90a12116420c805302aa00ec069819b051a00a40e3818c80a705240a6803b00ca014a03ac50908ae01ce34a869f0a1a1a82032c05f00e61d5c032875880e701cc3b785150ef901ce287808e80d3117c23484e280bb02cc03c80cd156d004e02e8009002601a403980390d3e146c0f140738012004c06b8595093d01a602e8009002601a433e803901ae00cc2ca8021186501a614b80410029017606880090e2e071c0098b8100d203ec01c80ef01e6035c01980950b2a0a5c14a83cd0892) (ReplayFast.packedGroup 4 0x4c025805503160212009c011028a032c00682570026016c03080550109004e00b80130022052c0a9801907c200e4019801f08ce02fc020401f80220b4c0068197083a00ec02240198022004c16e814b02a60514004800d04ae14242528c0106fe0074237803901ee111419640178a12002400681a70026107c20d841301da0a341ac8017003a006401c808900da017200bc4a30022004c16e814b02a6003412b844900ea00e460280e9010d004e28480010022052c0a981450196003412b822905862a6401b804b00b60b141f083d1010a07cc0e48b6a8023005c284801108b2004c00680090196007401380390055005e284801108b200345388a72802314240088013001a00c422b841d0836033c00b8359003200d40514019819600940048509003d005e008800d0062105420e80cb004a002428484570822004c0cb8aad05f6006400b802900e2153c55c8043088a1654060826680872c1c22840318a120034021825d14de107c20980090196011c55682fb0096006400b818b018200a42258031019201d2023c00d04ba1424638401f803a00e404b80710a9a175c024801f0102101404d401f8072025c0b6803f00f60ba419d80b4802300342848011003e107c20e80350115007e00680110a1206ec0234011801a14240298459008e)) (q (ReplayFast.packedGroup 3 0x26c0858bbd15190006000800d053a0a6c28480c700220594004814502a6053c1fe83870139004606880cb04ee0034284800900d2071c00980e3022a00cc074801d0152138c01084790922124c008801505c2018c16e80f70126037a00ac0150d621c7439b87270e1a14740fe85eb02a2192200ac009001a133c00b82d90a2618d439180150e11005e004800d099e18cc38287190e26091c00ac09f041600bc005801b06e2080c02740118d06004433f81530a2619ca009c5090029004600886830cba19e401183930a2a00b40cd803a802300342848145028e04fc16786730cf21454341400d801a004412b80cb028a) (q (ReplayFast.packedGroup 2 0x1ec08e80a901ba0142001c0cb00060134415803c8007015c4c485471482000c0268abb039a036c073811d15fa02aa000c00d0a12139400684cf0a1209dc000800901960044044800b00ba00e40808033003a02a401084e308f212442498015052e0102008c0cb001a133c0128b5b001200342678081005e) (ReplayFast.packedGroup 1 0x380010012000c068800500b1000e001807f0016003401f882b0195003606d81cd1576032a005c00f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16750 : (runProg 6 (evenMask 217) (s16750,get4 s16750 0) p16750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h56 h72 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6512 u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2657,Z3825⟩,⟨⟨(R Z326 u5 5),(R (R Z6864 u44 44) u108 108),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1507,(R u57 Z2951 57),(R Z5100 u22 22)⟩,⟨⟨Z678,Z7044,Z678,Z678⟩,Z1788,Z3259,(R Z5424 u22 22)⟩,⟨⟨Z934,(R Z7372 u104 104),Z934,Z934⟩,Z2345,Z3519,(R Z5833 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6606 u104 104) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1365 27),(R (R (R Z7830 u44 44) u108 108) u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2695,Z3879⟩,⟨⟨Z489,(R (R Z6898 u70 70) u118 118),Z489,Z489⟩,Z1543,(R u57 (R u27 Z3015 27) 57),(R Z5189 u56 56)⟩,⟨⟨(R Z745 u16 16),(R Z7139 u110 110),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1854,Z3299,(R Z5474 u22 22)⟩,⟨⟨(R u24 Z1008 24),(R (R Z7543 u104 104) u118 118),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2427,Z3596,Z5899⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6717 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z1395 27),Z2837,(R Z4917 u56 56)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1580 91),(R u57 Z3112 57),(R (R Z5323 u22 22) u56 56)⟩,⟨⟨(R u80 Z806 80),(R Z7161 u110 110),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u37 Z1972 37),Z3352,Z5601⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z7717 u44 44) u108 108),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R (R Z2537 u97 97) u117 117),Z3666,(R Z6057 u70 70)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6797,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1446,(R u121 Z2931 121),Z5075⟩,⟨⟨(R u80 Z608 80),(R (R Z7012 u70 70) u104 104),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u80 Z1644 80),Z3197,(R Z5369 u56 56)⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2170,Z3439,Z5737⟩,⟨⟨Z1194,(R Z7785 u110 110),Z1194,Z1194⟩,Z2618,Z3760,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6570 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1329,(R (R (R Z7818 u44 44) u108 108) u110 110),Z1329,Z1329⟩,(R Z2669 u56 56),Z3839⟩,⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R Z6868 u44 44) u108 108),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,Z1516,(R u121 Z2974 121),(R Z5134 u56 56)⟩,⟨⟨Z688,Z7059,Z688,Z688⟩,(R (R Z1813 u97 97) u103 103),Z3264,(R Z5440 u22 22)⟩,⟨⟨(R u91 Z964 91),(R (R Z7378 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2353 u38 38),Z3546,Z5850⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6616 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1380 91),(R (R Z7837 u110 110) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2703 37),Z3886⟩,⟨⟨Z501,(R Z6906 u70 70),Z501,Z501⟩,Z1548,(R u121 (R u91 Z3041 91) 121),(R Z5193 u22 22)⟩,⟨⟨(R u80 Z753 80),(R (R Z7146 u104 104) u110 110),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u37 Z1880 37),Z3307,(R (R Z5490 u22 22) u56 56)⟩,⟨⟨Z1025,(R (R (R Z7549 u44 44) u108 108) u118 118),Z1025,Z1025⟩,(R (R Z2434 u103 103) u109 109),Z3614,Z5974⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6724 u44 44) u70 70) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1399 27),(R (R Z2853 u103 103) u117 117),(R Z4965 u22 22)⟩,⟨⟨Z565,(R (R Z6986 u70 70) u110 110),Z565,Z565⟩,(R u91 Z1591 91),(R u121 Z3138 121),Z5329⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z7177,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R (R Z2032 u38 38) u56 56),Z3373,(R Z5648 u56 56)⟩,⟨⟨(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118),(R Z7771 u104 104),(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118),(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118)⟩,(R Z2565 u34 34),Z3690,(R (R Z6072 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6801,(R u72 Z173 72),(R u72 Z173 72)⟩,Z1476,(R u121 Z2935 121),(R Z5084 u56 56)⟩,⟨⟨(R Z642 u5 5),(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z3210 u110 110) u118 118),(R Z5378 u56 56)⟩,⟨⟨(R Z905 u22 22),(R Z7271 u104 104),(R Z905 u22 22),(R Z905 u22 22)⟩,(R Z2217 u108 108),Z3447,Z5750⟩,⟨⟨(R u24 Z1206 24),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2632,Z3789,Z6218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6577 u110 110),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1345,(R (R (R Z7822 u44 44) u108 108) u110 110),Z1345,Z1345⟩,Z2680,Z3860⟩,⟨⟨(R u65 Z437 65),(R Z6878 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1528,(R u121 Z2978 121),Z5150⟩,⟨⟨(R Z694 u16 16),Z7086,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1824,Z3270,(R Z5452 u22 22)⟩,⟨⟨(R u91 Z977 91),(R (R Z7532 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2389,Z3566,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z6629 u44 44) u108 108) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1385 91),(R Z7849 u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z4307⟩,⟨⟨Z508,(R (R Z6911 u70 70) u110 110),Z508,Z508⟩,(R u27 Z1554 27),Z3096,(R Z5221 u22 22)⟩,⟨⟨(R u80 Z758 80),(R Z7151 u104 104),(R u80 Z758 80),(R u80 Z758 80)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3313,(R (R Z5503 u22 22) u56 56)⟩,⟨⟨Z1035,(R (R Z7698 u44 44) u108 108),Z1035,Z1035⟩,Z2443,Z3619,(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6728 u70 70) u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1422 91),(R (R Z2858 u103 103) u117 117),(R Z5017 u56 56)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z7004 u70 70),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1603,Z3166,Z5349⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z7206,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3380,(R Z5703 u56 56)⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z7775 u104 104),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,(R u98 Z2583 98),Z3716,(R (R Z6080 u70 70) u110 110)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6832 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R Z1495 u85 85),(R u121 Z2942 121),(R Z5090 u22 22)⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7020 u44 44) u70 70) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u102 (R u98 Z1750 98) 102),Z3234,Z5402⟩,⟨⟨Z913,(R Z7312 u104 104),Z913,Z913⟩,(R u37 Z2278 37),Z3463,Z5773⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,Z2644,Z3813,Z6366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1351,(R (R Z7826 u44 44) u108 108),Z1351,Z1351⟩,Z2690,Z3868⟩,⟨⟨Z459,(R (R (R Z6894 u44 44) u70 70) u108 108),Z459,Z459⟩,Z1537,Z2999,Z5176⟩,⟨⟨(R u80 Z709 80),Z7119,(R u80 Z709 80),(R u80 Z709 80)⟩,(R (R Z1840 u34 34) u44 44),Z3277,(R Z5461 u22 22)⟩,⟨⟨(R u24 Z995 24),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2404,Z3577,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6664 u110 110) u118 118),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1390 91),(R Z2827 u56 56),(R Z4659 u56 56)⟩,⟨⟨(R u27 Z518 27),(R (R Z6924 u70 70) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1564 27),(R Z3102 u108 108),(R Z5315 u22 22)⟩,⟨⟨Z764,(R (R (R Z7155 u44 44) u108 108) u118 118),Z764,Z764⟩,(R u37 Z1962 37),Z3325,(R Z5508 u22 22)⟩,⟨⟨(R Z1040 u88 88),(R (R Z7713 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R (R Z2482 u104 104) u108 108) u110 110),Z3658,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6750,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1427 91),(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z5052 u56 56)⟩,⟨⟨(R u80 Z596 80),(R Z7008 u70 70),(R u80 Z596 80),(R u80 Z596 80)⟩,(R u24 Z1624 24),Z3175,Z5360⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7245 u118 118),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2117,Z3390,Z5716⟩,⟨⟨(R u24 Z1158 24),(R (R (R Z7779 u44 44) u108 108) u118 118),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2600,Z3747,Z6114⟩⟩,⟨⟨⟨Z300,(R (R Z6857 u104 104) u110 110),Z300,Z300⟩,Z1501,Z2946,(R Z5095 u22 22)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7025 u70 70) u110 110),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u102 (R u98 Z1756 98) 102),Z3247,Z5415⟩,⟨⟨Z930,(R (R Z7363 u44 44) u108 108),Z930,Z930⟩,Z2333,Z3496,(R Z5784 u56 56)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7806 u104 104) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2650,Z3818,Z6394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6518,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1307,(R (R Z7812 u104 104) u118 118),Z1307,Z1307⟩,Z2661,Z3830⟩,⟨⟨(R u72 Z334 72),(R (R Z6865 u44 44) u108 108),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1510,(R u57 Z2953 57),(R Z5101 u22 22)⟩,⟨⟨Z679,(R Z7045 u104 104),Z679,Z679⟩,Z1791,Z3260,(R Z5431 u22 22)⟩,⟨⟨Z935,(R (R Z7374 u104 104) u118 118),Z935,Z935⟩,Z2348,Z3524,(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6607 u104 104) u110 110),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z1377 27),(R (R (R Z7831 u44 44) u108 108) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2696,Z3880⟩,⟨⟨Z495,(R Z6899 u70 70),Z495,Z495⟩,Z1544,(R u121 (R u91 Z3029 91) 121),Z5190⟩,⟨⟨(R Z748 u16 16),Z7140,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u98 Z1860 98),Z3301,(R Z5478 u22 22)⟩,⟨⟨Z1013,(R (R (R Z7546 u44 44) u108 108) u110 110),Z1013,Z1013⟩,(R (R Z2429 u103 103) u109 109),Z3602,(R Z5922 u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6720 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1396 27),Z2839,Z4919⟩,⟨⟨(R u91 Z557 91),(R (R Z6953 u70 70) u110 110),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1584 91),(R u57 Z3117 57),(R Z5326 u22 22)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z7164 u118 118),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u37 Z1973 37),Z3353,(R Z5604 u56 56)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7720 u110 110) u118 118),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2541,Z3668,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6798 u104 104),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1447,(R u121 Z2932 121),Z5076⟩,⟨⟨Z618,(R (R (R Z7013 u70 70) u104 104) u118 118),Z618,Z618⟩,(R u80 Z1648 80),(R (R Z3205 u110 110) u118 118),Z5370⟩,⟨⟨(R Z878 u85 85),(R (R Z7266 u104 104) u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,(R Z2195 u44 44),Z3441,(R Z5747 u56 56)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z7789,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2621,Z3763,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6571 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1330,(R (R (R Z7819 u44 44) u108 108) u110 110),Z1330,Z1330⟩,Z2674,Z3854⟩,⟨⟨(R u1 Z411 1),(R Z6869 u110 110),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1519,(R u121 Z2975 121),Z5138⟩,⟨⟨Z689,(R (R Z7061 u44 44) u108 108),Z689,Z689⟩,(R (R Z1814 u97 97) u103 103),Z3265,(R Z5441 u22 22)⟩,⟨⟨(R u91 Z967 91),(R (R Z7385 u110 110) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2354 u38 38),Z3550,Z5851⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6618 u104 104) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1381 91),(R Z7838 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 (R u21 Z2710 21) 37),(R Z4175 u56 56)⟩,⟨⟨Z504,(R Z6908 u70 70),Z504,Z504⟩,Z1549,Z3074,(R Z5204 u56 56)⟩,⟨⟨(R u80 Z754 80),(R Z7147 u104 104),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u37 Z1882 37),Z3308,(R Z5491 u22 22)⟩,⟨⟨Z1029,(R (R Z7550 u44 44) u108 108),Z1029,Z1029⟩,Z2435,Z3615,Z5986⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6725 u70 70) u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1400 27),(R (R Z2855 u103 103) u117 117),Z5005⟩,⟨⟨(R Z586 u16 16),(R (R Z7001 u70 70) u104 104),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u91 Z1592 91),(R u121 Z3144 121),Z5338⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z7179,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R (R Z2033 u8 8) u38 38),Z3375,Z5656⟩,⟨⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R Z7772 u104 104),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,(R u98 Z2570 98),Z3691,(R (R (R Z6073 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z6803 u118 118),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1477,(R u121 Z2939 121),Z5085⟩,⟨⟨(R Z643 u5 5),(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z3211,(R Z5399 u56 56)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z7275 u44 44) u108 108) u118 118),(R Z906 u22 22),(R Z906 u22 22)⟩,(R Z2219 u108 108),Z3449,Z5751⟩,⟨⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,Z2636,Z3799,Z6226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6579 u110 110),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1346,(R (R Z7823 u44 44) u108 108),Z1346,Z1346⟩,Z2682,Z3861⟩,⟨⟨(R u65 Z443 65),(R Z6885 u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1530,(R u121 Z2979 121),Z5155⟩,⟨⟨(R u80 Z698 80),(R Z7087 u104 104),(R u80 Z698 80),(R u80 Z698 80)⟩,Z1825,Z3271,(R Z5455 u22 22)⟩,⟨⟨(R u91 Z980 91),(R Z7533 u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2392,Z3569,(R Z5858 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z6630 u44 44) u108 108) u110 110),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u91 Z1387 91),(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z4327 u22 22)⟩,⟨⟨Z509,(R (R Z6914 u70 70) u118 118),Z509,Z509⟩,(R u27 Z1558 27),(R Z3099 u108 108),(R Z5308 u56 56)⟩,⟨⟨(R u80 Z759 80),(R (R (R Z7152 u44 44) u108 108) u110 110),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u37 Z1959 37),Z3314,(R (R Z5504 u22 22) u56 56)⟩,⟨⟨(R Z1036 u88 88),(R Z7699 u110 110),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2449,Z3620,Z6014⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6730 u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1423 91),Z2890,(R Z5038 u56 56)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z7005 u70 70),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1606,Z3172,Z5350⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z7207 u104 104),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u57 Z2076 57),Z3382,Z5710⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z7776 u44 44) u108 108) u110 110),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R u98 Z2587 98),Z3742,(R Z6082 u70 70)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z6849 u44 44) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,Z1496,(R u121 Z2943 121),(R Z5091 u22 22)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7021 u44 44) u70 70) u108 108),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u102 (R u98 Z1751 98) 102),Z3236,(R Z5404 u56 56)⟩,⟨⟨Z920,(R Z7347 u110 110),Z920,Z920⟩,(R u37 Z2285 37),Z3465,(R Z5775 u56 56)⟩,⟨⟨Z1254,(R (R Z7803 u104 104) u110 110),Z1254,Z1254⟩,Z2646,Z3814,(R Z6370 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1354,(R (R (R Z7827 u44 44) u108 108) u118 118),Z1354,Z1354⟩,Z2691,Z3873⟩,⟨⟨Z471,(R (R Z6895 u70 70) u110 110),Z471,Z471⟩,Z1539,(R u57 (R u27 Z3003 27) 57),Z5177⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z7121 u44 44) u108 108),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R Z1841 u34 34),Z3280,(R Z5462 u22 22)⟩,⟨⟨(R u24 Z1001 24),(R (R Z7540 u104 104) u110 110),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2406,Z3589,(R Z5871 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z6666 u110 110),Z88,Z88⟩,(R u91 Z1391 91),(R Z2829 u56 56),(R Z4906 u22 22)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1566 27),(R Z3103 u108 108),(R Z5316 u22 22)⟩,⟨⟨Z765,(R (R Z7156 u44 44) u108 108),Z765,Z765⟩,(R u37 Z1969 37),Z3326,(R Z5568 u56 56)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7714 u44 44) u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u57 Z2490 57),Z3660,(R Z6034 u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6757 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1428 91),(R u57 Z2925 57),Z5056⟩,⟨⟨(R u80 Z602 80),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z1629 u16 16),Z3178,Z5361⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7258 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u98 Z2152 98),Z3432,(R Z5734 u56 56)⟩,⟨⟨(R u21 Z1161 21),(R (R Z7780 u44 44) u108 108),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2604,Z3749,(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z6859 u104 104),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1503,(R u57 Z2947 57),(R Z5096 u22 22)⟩,⟨⟨Z671,(R (R Z7028 u70 70) u118 118),Z671,Z671⟩,(R u98 (R Z1762 u97 97) 98),Z3251,Z5416⟩,⟨⟨Z931,(R Z7367 u118 118),Z931,Z931⟩,Z2339,Z3508,(R Z5785 u56 56)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7807 u104 104) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2651,Z3820,(R (R Z6506 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6526,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1324,(R (R Z7815 u104 104) u118 118),Z1324,Z1324⟩,Z2662,Z3835⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R (R Z6866 u44 44) u108 108) u118 118),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1512,(R u57 Z2956 57),(R Z5111 u56 56)⟩,⟨⟨Z680,(R (R Z7046 u44 44) u108 108),Z680,Z680⟩,Z1811,Z3262,(R Z5432 u22 22)⟩,⟨⟨(R u27 Z945 27),(R Z7375 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2350 u38 38),Z3525,(R Z5848 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6608 u104 104) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1378 91),(R (R Z7832 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2697,Z3881⟩,⟨⟨Z498,(R Z6900 u70 70),Z498,Z498⟩,Z1546,(R u121 (R u91 Z3038 91) 121),Z5191⟩,⟨⟨(R u80 Z751 80),(R Z7142 u118 118),(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R Z1869 u104 104) u108 108),Z3304,(R Z5479 u22 22)⟩,⟨⟨Z1018,(R (R Z7547 u44 44) u108 108),Z1018,Z1018⟩,(R (R Z2430 u103 103) u109 109),Z3603,(R Z5954 u70 70)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6722 u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u27 Z1397 27),Z2841,(R Z4948 u56 56)⟩,⟨⟨(R u91 Z558 91),(R (R Z6956 u70 70) u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1586 91),(R u57 Z3118 57),Z5327⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z7167 u118 118),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u37 Z1974 37),Z3359,(R Z5613 u56 56)⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,Z2552,Z3670,(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6799 u44 44) u108 108),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u21 Z1455 21),(R u121 Z2933 121),Z5077⟩,⟨⟨Z628,(R (R Z7014 u70 70) u104 104),Z628,Z628⟩,(R u80 Z1651 80),(R (R Z3208 u110 110) u118 118),Z5371⟩,⟨⟨Z883,(R Z7267 u104 104),Z883,Z883⟩,Z2207,Z3443,(R Z5748 u56 56)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z7795 u118 118),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2626,Z3776,Z6198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6572 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1331,(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),Z1331,Z1331⟩,Z2675,Z3858⟩,⟨⟨(R u1 Z417 1),(R (R Z6871 u110 110) u118 118),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1525 u22 22),(R u121 Z2976 121),Z5141⟩,⟨⟨Z690,(R Z7062 u110 110),Z690,Z690⟩,(R (R Z1817 u97 97) u103 103),Z3267,(R Z5442 u22 22)⟩,⟨⟨(R u91 Z970 91),(R Z7392 u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2382,Z3551,Z5852⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6620 u104 104) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1383 91),(R (R Z7840 u110 110) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 (R u21 Z2716 21) 37),Z4271⟩,⟨⟨Z506,(R (R Z6909 u70 70) u104 104),Z506,Z506⟩,Z1550,(R Z3075 u44 44),Z5206⟩,⟨⟨(R u80 Z755 80),(R (R Z7149 u104 104) u118 118),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u37 Z1883 37),Z3310,(R Z5492 u22 22)⟩,⟨⟨Z1030,(R (R Z7554 u110 110) u118 118),Z1030,Z1030⟩,Z2437,Z3616,Z5994⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6726 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1401 27),(R (R Z2856 u103 103) u117 117),Z5010⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z7002 u44 44) u70 70) u108 108),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u91 Z1597 91),(R (R Z3155 u109 109) u117 117),Z5340⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z7180 u104 104),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3376,(R Z5659 u56 56)⟩,⟨⟨Z1148,(R (R Z7773 u104 104) u118 118),Z1148,Z1148⟩,(R u98 Z2577 98),Z3694,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6804,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1483,(R u121 Z2940 121),Z5086⟩,⟨⟨(R Z644 u5 5),(R (R (R Z7018 u44 44) u70 70) u108 108),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z3219,Z5400⟩,⟨⟨(R Z909 u22 22),(R (R Z7280 u110 110) u118 118),(R Z909 u22 22),(R Z909 u22 22)⟩,(R Z2220 u108 108),Z3456,Z5752⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,Z2639,Z3810,Z6250⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6586,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1347,(R (R (R Z7824 u44 44) u108 108) u118 118),Z1347,Z1347⟩,Z2686,Z3863⟩,⟨⟨(R u65 Z450 65),(R Z6892 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1531,(R u121 Z2982 121),(R Z5174 u56 56)⟩,⟨⟨(R u80 Z700 80),(R (R Z7088 u44 44) u108 108),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1828,Z3274,(R Z5457 u22 22)⟩,⟨⟨(R u91 Z982 91),Z7534,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2398,Z3572,(R Z5863 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6631 u44 44) u108 108) u110 110),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1388 91),(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z4359 u22 22)⟩,⟨⟨Z510,(R Z6921 u70 70),Z510,Z510⟩,(R u27 Z1559 27),Z3100,(R Z5313 u22 22)⟩,⟨⟨(R u80 Z760 80),(R (R Z7153 u44 44) u108 108),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u37 Z1960 37),Z3315,(R (R Z5505 u22 22) u56 56)⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2460 u16 16) u44 44),Z3642,Z6016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6734,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1424 91),(R (R (R Z2908 u88 88) u104 104) u118 118),Z5040⟩,⟨⟨(R u80 Z592 80),(R (R Z7006 u70 70) u118 118),(R u80 Z592 80),(R u80 Z592 80)⟩,(R u24 Z1608 24),Z3173,Z5352⟩,⟨⟨(R u80 Z826 80),(R Z7212 u118 118),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u121 Z2093 121),Z3384,(R Z5713 u56 56)⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R (R Z7777 u44 44) u108 108),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R Z2589 u118 118),Z3743,(R Z6086 u70 70)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6850 u110 110),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R Z1499 u85 85),(R u121 Z2944 121),(R Z5092 u22 22)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7023 u70 70) u110 110),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u98 Z1752 98),Z3239,(R Z5408 u56 56)⟩,⟨⟨Z922,(R Z7350 u118 118),Z922,Z922⟩,(R u37 Z2291 37),Z3489,(R Z5779 u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7804 u104 104) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2647,Z3816,(R Z6372 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,(R (R Z7828 u44 44) u108 108),Z1355,Z1355⟩,Z2692,Z3874⟩,⟨⟨Z475,(R Z6896 u70 70),Z475,Z475⟩,Z1541,(R u57 (R u27 Z3012 27) 57),(R Z5187 u56 56)⟩,⟨⟨Z724,(R Z7137 u104 104),Z724,Z724⟩,(R u98 Z1847 98),Z3283,(R Z5463 u22 22)⟩,⟨⟨(R u24 Z1002 24),(R Z7541 u104 104),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2407,Z3593,Z5872⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6713 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1393 91),(R Z2830 u56 56),Z4910⟩,⟨⟨(R u27 Z531 27),(R (R Z6926 u70 70) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1571 27),(R u57 Z3106 57),(R Z5320 u22 22)⟩,⟨⟨Z770,(R (R Z7157 u44 44) u108 108),Z770,Z770⟩,(R u37 Z1970 37),Z3339,Z5591⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z7715 u44 44) u108 108) u118 118),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u121 Z2516 121),Z3661,(R Z6038 u70 70)⟩⟩,⟨⟨⟨Z141,Z6760,Z141,Z141⟩,(R u91 Z1429 91),(R u57 Z2929 57),(R Z5058 u22 22)⟩,⟨⟨(R u80 Z603 80),(R (R (R Z7010 u70 70) u104 104) u110 110),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u80 Z1635 80),Z3181,Z5362⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7259 u110 110),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u98 Z2163 98),Z3433,Z5735⟩,⟨⟨(R u21 Z1164 21),(R (R Z7781 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2613,Z3750,(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6860 u104 104) u118 118),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1504,(R u57 Z2949 57),(R (R Z5098 u22 22) u56 56)⟩,⟨⟨Z676,(R (R Z7031 u70 70) u118 118),Z676,Z676⟩,Z1765,Z3257,Z5417⟩,⟨⟨Z932,(R (R (R Z7370 u44 44) u104 104) u108 108),Z932,Z932⟩,Z2341,Z3510,Z5788⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7808 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2655,Z3823,(R (R Z6507 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6569 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1328,(R (R Z7816 u104 104) u118 118),Z1328,Z1328⟩,Z2663,Z3837⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6867 u44 44) u108 108),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,Z1513,(R u121 Z2973 121),(R Z5123 u56 56)⟩,⟨⟨Z681,(R Z7050 u118 118),Z681,Z681⟩,(R (R Z1812 u97 97) u103 103),Z3263,(R Z5436 u22 22)⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2351 u38 38),Z3545,(R Z5849 u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6614 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1379 91),(R (R Z7834 u110 110) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2699,Z3883⟩,⟨⟨Z500,(R Z6901 u70 70),Z500,Z500⟩,Z1547,(R u121 (R u91 Z3040 91) 121),Z5192⟩,⟨⟨(R u80 Z752 80),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u37 Z1879 37),Z3305,(R Z5480 u22 22)⟩,⟨⟨Z1019,(R (R Z7548 u44 44) u108 108),Z1019,Z1019⟩,(R (R Z2432 u103 103) u109 109),Z3613,Z5958⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6723 u70 70) u104 104),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1398 27),Z2850,(R Z4959 u22 22)⟩,⟨⟨Z560,(R (R (R Z6985 u44 44) u70 70) u108 108),Z560,Z560⟩,(R u91 Z1590 91),(R u121 Z3132 121),Z5328⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z7170 u118 118),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,Z2016,Z3372,Z5636⟩,⟨⟨(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118),(R (R Z7770 u104 104) u110 110),(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118),(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118)⟩,Z2554,Z3689,(R (R Z6070 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6800 u110 110),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1470,(R u121 Z2934 121),Z5081⟩,⟨⟨(R Z640 u5 5),(R (R Z7015 u70 70) u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1654 u88 88),(R (R Z3209 u110 110) u118 118),Z5372⟩,⟨⟨Z898,(R (R Z7269 u104 104) u118 118),Z898,Z898⟩,Z2214,Z3446,(R Z5749 u56 56)⟩,⟨⟨(R Z1199 u88 88),(R (R (R (R Z7797 u44 44) u104 104) u108 108) u110 110),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2630,Z3786,(R (R Z6206 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6574 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1344,(R (R (R Z7821 u44 44) u108 108) u110 110),Z1344,Z1344⟩,Z2678,Z3859⟩,⟨⟨(R u65 Z434 65),(R Z6872 u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1526 u22 22),(R u121 Z2977 121),(R Z5144 u56 56)⟩,⟨⟨Z691,(R Z7065 u118 118),Z691,Z691⟩,Z1818,Z3268,(R Z5443 u22 22)⟩,⟨⟨(R u91 Z971 91),(R Z7531 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2385,Z3564,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6624 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1384 91),(R Z7846 u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u37 (R u21 Z2720 21) 37),Z4303⟩,⟨⟨Z507,(R (R (R Z6910 u44 44) u70 70) u108 108),Z507,Z507⟩,Z1552,(R Z3077 u44 44),(R Z5215 u22 22)⟩,⟨⟨(R u80 Z757 80),(R Z7150 u104 104),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u37 Z1885 37),Z3311,(R Z5493 u22 22)⟩,⟨⟨Z1031,(R Z7564 u118 118),Z1031,Z1031⟩,Z2438,Z3618,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6727 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1404 27),(R Z2857 u103 103),Z5011⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7003 u70 70) u110 110),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u91 Z1598 91),Z3158,Z5341⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z7182 u110 110),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3378,Z5691⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R Z7774 u104 104),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,(R u98 Z2581 98),Z3696,(R (R Z6078 u70 70) u110 110)⟩⟩,⟨⟨⟨Z191,Z6830,Z191,Z191⟩,(R Z1494 u85 85),(R u121 Z2941 121),(R Z5089 u22 22)⟩,⟨⟨Z650,(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),Z650,Z650⟩,(R u102 (R u98 Z1749 98) 102),Z3233,Z5401⟩,⟨⟨Z911,Z7311,Z911,Z911⟩,(R Z2221 u108 108),Z3460,Z5772⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,Z2642,Z3811,Z6358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1350,(R (R Z7825 u44 44) u108 108),Z1350,Z1350⟩,Z2688,Z3866⟩,⟨⟨Z455,(R (R Z6893 u70 70) u104 104),Z455,Z455⟩,Z1535,Z2998,Z5175⟩,⟨⟨Z703,(R Z7089 u110 110),Z703,Z703⟩,Z1837,Z3276,(R (R Z5460 u22 22) u56 56)⟩,⟨⟨Z989,Z7537,Z989,Z989⟩,Z2403,Z3575,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z6642 u44 44) u108 108) u118 118),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u91 Z1389 91),Z2806,(R Z4363 u22 22)⟩,⟨⟨Z511,(R Z6923 u70 70),Z511,Z511⟩,(R u27 Z1560 27),(R Z3101 u108 108),(R Z5314 u22 22)⟩,⟨⟨Z761,(R (R Z7154 u44 44) u108 108),Z761,Z761⟩,(R u37 Z1961 37),Z3316,(R Z5507 u22 22)⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z7712 u44 44) u108 108) u110 110),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u80 Z2471 80),Z3645,Z6022⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6741 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1425 91),(R (R (R Z2909 u88 88) u104 104) u118 118),Z5041⟩,⟨⟨Z593,(R Z7007 u70 70),Z593,Z593⟩,(R u24 Z1621 24),Z3174,Z5356⟩,⟨⟨Z830,(R Z7242 u110 110),Z830,Z830⟩,(R u121 Z2106 121),Z3388,Z5715⟩,⟨⟨(R u24 Z1155 24),(R (R Z7778 u44 44) u108 108),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2594,Z3746,(R Z6094 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,Z1500,(R u121 Z2945 121),(R Z5093 u22 22)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u102 (R u98 Z1755 98) 102),Z3245,(R Z5412 u56 56)⟩,⟨⟨Z925,(R Z7362 u104 104),Z925,Z925⟩,Z2332,Z3495,(R Z5783 u56 56)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7805 u104 104) u110 110) u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2649,Z3817,(R (R Z6374 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6605 u104 104) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1356,(R (R Z7829 u44 44) u108 108),Z1356,Z1356⟩,Z2693,Z3875⟩,⟨⟨Z478,(R Z6897 u70 70),Z478,Z478⟩,Z1542,(R u57 (R u27 Z3014 27) 57),(R Z5188 u56 56)⟩,⟨⟨Z739,(R (R Z7138 u44 44) u108 108),Z739,Z739⟩,(R u98 Z1848 98),Z3292,(R (R Z5469 u22 22) u56 56)⟩,⟨⟨Z1005,(R Z7542 u104 104),Z1005,Z1005⟩,Z2414,Z3595,(R Z5879 u70 70)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6715 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1394,(R Z2831 u56 56),Z4914⟩,⟨⟨(R u91 Z548 91),(R (R Z6951 u70 70) u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1572 27),(R u57 Z3111 57),(R Z5321 u22 22)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z7160 u110 110) u118 118),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u37 Z1971 37),Z3341,(R Z5594 u56 56)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7716 u44 44) u108 108),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u121 Z2529 121),Z3663,(R Z6046 u70 70)⟩⟩,⟨⟨⟨Z161,(R (R Z6772 u44 44) u108 108),Z161,Z161⟩,(R u91 Z1430 91),(R u121 Z2930 121),(R Z5073 u22 22)⟩,⟨⟨Z605,(R (R Z7011 u70 70) u104 104),Z605,Z605⟩,(R u80 Z1642 80),Z3188,Z5366⟩,⟨⟨(R u65 Z859 65),(R Z7262 u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2166 u108 108) u110 110),Z3434,Z5736⟩,⟨⟨Z1193,(R (R Z7784 u110 110) u118 118),Z1193,Z1193⟩,Z2616,Z3756,Z6154⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z6863 u44 44) u108 108) u110 110),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1506,(R u57 Z2950 57),(R Z5099 u22 22)⟩,⟨⟨Z677,(R (R Z7034 u70 70) u118 118),Z677,Z677⟩,Z1787,Z3258,(R Z5418 u22 22)⟩,⟨⟨Z933,(R (R Z7371 u104 104) u110 110),Z933,Z933⟩,Z2342,Z3517,(R Z5819 u56 56)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7809 u104 104) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2656,Z3824,(R Z6510 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16750 ok16750)
