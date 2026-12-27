import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s23329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153024867290284083) (lf 57349) (lf 57349)) (node (lf 130304812884133) (lf 990876586591518746) (lf 130304812884133) (lf 130304812884133)) (lf 1892455) (lf 3309933)) (node (node (lf 1302673) (lf 6936669400828223897608) (lf 1302673) (lf 1302673)) (node (lf 8120639541) (lf 1062937480372518944) (lf 8120639541) (lf 8120639541)) (lf 8657903665) (lf 1117015862554853472)) (node (node (lf 86871888846994) (lf 8707854069482969071624) (lf 86871888846994) (lf 86871888846994)) (node (lf 70922862469153) (lf 990888681219424304) (lf 70922862469153) (lf 70922862469153)) (lf 141304224653501) (lf 9298276032309361573990)) (node (node (lf 319523) (lf 1062926485121695756) (lf 319523) (lf 319523)) (node (lf 1810525) (lf 120953661784132) (lf 1810525) (lf 1810525)) (lf 3326251) (lf 135800021696538))) (node (node (node (lf 1089541) (lf 12013256774) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 738678306127511584) (lf 3288719401) (lf 3288719401)) (lf 66527500738601) (lf 11543904323)) (node (node (lf 1237139) (lf 8707583853505326350344) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 1044925280483311652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056403) (lf 8265006121918684200988)) (node (node (lf 88521223397517) (lf 693631313797922828) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 1044931877956026416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8658034785) (lf 1112518859460280328)) (node (node (lf 8412526040113757855906) (lf 990868890144440332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12913288357932669026390) (lf 1062970465587003462) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3309885) (lf 98417028874272))) (node (node (node (lf 4764803079) (lf 16576790608) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 8707709967489032486944) (lf 417827) (lf 417827)) (lf 1941613) (lf 810740301567524904)) (node (node (lf 954862087519223940) (lf 8560081958509419560968) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11658900736126696767516) (lf 990882085357715492) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 16443547829) (lf 109964049088576)) (node (node (lf 14832345229) (lf 720652913575460876) (lf 14832345229) (lf 14832345229)) (node (lf 876635) (lf 990895278289190972) (lf 876635) (lf 876635)) (lf 3227913) (lf 76973800554508)) (node (node (lf 31338833158153) (lf 720660608143589402) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657838173) (lf 7382745168) (lf 8657838173) (lf 8657838173)) (lf 3342663) (lf 1044933530847346724))) (node (node (node (lf 6198790635083801870468) (lf 5903588682303826657288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564857) (lf 1153009474127577120) (lf 1564857) (lf 1564857)) (lf 8657952877) (lf 864790094165835828)) (node (node (lf 88520954929289) (lf 1062924286098440200) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341807) (lf 846773494351364144) (lf 4228341807) (lf 4228341807)) (lf 8523833451) (lf 9298167918430513791028)) (node (node (lf 87046201075363972919820312) (lf 792710506539778060) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 6376054855) (lf 5369282628) (lf 6376054855) (lf 6376054855)) (lf 3211553) (lf 738675004706947098)) (node (node (lf 128105521225897) (lf 8560081968405024210970) (lf 128105521225897) (lf 128105521225897)) (node (lf 15369789603) (lf 140746079191134) (lf 15369789603) (lf 15369789603)) (lf 3277145) (lf 1044933531652653104)))) (node (node (node (node (lf 155655) (lf 16576544836) (lf 155655) (lf 155655)) (node (lf 1062952877965025444) (lf 84669777969178) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 135255501365474) (lf 3391859)) (node (node (lf 10805715085) (lf 8117261021547782684680) (lf 10805715085) (lf 10805715085)) (node (lf 12416622745) (lf 792723699739787300) (lf 12416622745) (lf 12416622745)) (lf 958515) (lf 1144050654458658936)) (node (node (lf 1286173) (lf 1062924286098653192) (lf 1286173) (lf 1286173)) (node (lf 141300197744829) (lf 96764405874736) (lf 141300197744829) (lf 141300197744829)) (lf 139104127525053) (lf 806229004821676040)) (node (node (lf 1017911383462019235) (lf 990868890010042380) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12839492374438441861148) (lf 1062977062656868420) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3309873) (lf 806241101060374560))) (node (node (node (lf 2483134469) (lf 120958292295760) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 6936768493214165762080) (lf 97318524526761) (lf 97318524526761)) (lf 136904835899561) (lf 109961364504600)) (node (node (lf 14161207443) (lf 738665110243147784) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261234) (lf 990882084149575716) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9224480056518695862450) (lf 7084306415907579953182)) (node (node (lf 12684861595) (lf 693631315811188748) (lf 12684861595) (lf 12684861595)) (node (lf 1459212463387459588) (lf 1153018270220927024) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1157564759124410592) (lf 1112473779751305228)) (node (node (lf 8412526040113757855876) (lf 1062926485121908748) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1843297) (lf 140746079060038) (lf 1843297) (lf 1843297)) (lf 3440961) (lf 1112518861070893088))) (node (node (node (lf 11208302727) (lf 120953661784115) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 87966299488288) (lf 1466531) (lf 1466531)) (lf 16913375460) (lf 98967590404148)) (node (node (lf 10671562903) (lf 846751501300236296) (lf 10671562903) (lf 10671562903)) (node (lf 106115557073053) (lf 8707908128071660404772) (lf 106115557073053) (lf 106115557073053)) (lf 2089207) (lf 117661167353942)) (node (node (lf 34636831121435) (lf 738667310071709708) (lf 34636831121435) (lf 34636831121435)) (node (lf 6107603027) (lf 103361475641404) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 135799082041356)) (node (node (lf 89464347826477860678582280) (lf 720660610156855322) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 70925010313249) (lf 1153049056546455632) (lf 70925010313249) (lf 70925010313249)) (lf 3260747) (lf 98417297440804))) (node (node (node (lf 147336437276676) (lf 630578719186059272) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564851) (lf 1062937480238071840) (lf 1564851) (lf 1564851)) (lf 7449944145) (lf 109963646206010)) (node (node (lf 101715631349897) (lf 990866690986786824) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 990888681219326000) (lf 17114341567) (lf 17114341567)) (lf 17114816699) (lf 9298167925027583557696)) (node (node (lf 88521357631641) (lf 9445525676248111906828) (lf 88521357631641) (lf 88521357631641)) (node (lf 135254360342678) (lf 129749620408388) (lf 135254360342678) (lf 135254360342678)) (lf 3195173) (lf 846761396367941658)) (node (node (lf 8560118009301034123400) (lf 846761397039104026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57731139018789) (lf 3277149) (lf 1153057306105086000)))) (node (node (node (node (lf 548899) (lf 135805256138820) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 84669778083866) (lf 7449485359) (lf 7449485359)) (lf 1908841) (lf 3449251)) (node (node (lf 11879587985) (lf 9445426594857286320136) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 792723701753053220) (lf 16711688377) (lf 16711688377)) (lf 2056437) (lf 963864888726962204)) (node (node (lf 33537051025421) (lf 9445777875628221857800) (lf 33537051025421) (lf 33537051025421)) (node (lf 141300197728433) (lf 8707854091473201627184) (lf 141300197728433) (lf 141300197728433)) (lf 1153061709118619838) (lf 846775145363636232)) (node (node (lf 10773348921001831055364) (lf 76973196492812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 138553499295956) (lf 120952453726278) (lf 138553499295956) (lf 138553499295956)) (lf 3359031) (lf 135800424005664))) (node (node (node (lf 1122437) (lf 7986724944) (lf 1122437) (lf 1122437)) (node (lf 7084346957107568115856) (lf 8117360113933724549152) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1049465172316979368) (lf 837755302262030364)) (node (node (lf 14295474323) (lf 8560027915313891016712) (lf 14295474323) (lf 14295474323)) (node (lf 35738222026781) (lf 990882084149657636) (lf 35738222026781) (lf 35738222026781)) (lf 7852564533) (lf 963880282695057448)) (node (node (lf 121508719730843) (lf 6936696424625011425292) (lf 121508719730843) (lf 121508719730843)) (node (lf 1468220762288046086) (lf 103360401801276) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 3162371) (lf 806241099718197260)) (node (node (lf 11745419427) (lf 1044912086746726412) (lf 11745419427) (lf 11745419427)) (node (lf 53332690051105) (lf 140746079191110) (lf 53332690051105) (lf 53332690051105)) (lf 3227973) (lf 846775147242684452))) (node (node (node (lf 1188963496369373188) (lf 12013387870) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363716797751741530148) (lf 1062937480237973536) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 138554371768492) (lf 123156846215264)) (node (node (lf 14429708439) (lf 8707709954294892953608) (lf 14429708439) (lf 14429708439)) (node (lf 7084401006900703232156) (lf 9445795905419894161444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 113643749955258445950943288) (lf 1135023665873649748)) (node (node (lf 12819112095) (lf 8707601870102859120652) (lf 12819112095) (lf 12819112095)) (node (lf 117661972979858) (lf 990895279497248828) (lf 117661972979858) (lf 117661972979858)) (lf 3326221) (lf 1112518859728715788)) (node (node (lf 128104984289447) (lf 8560027925209495666714) (lf 128104984289447) (lf 128104984289447)) (node (lf 141302345474209) (lf 120953661800540) (lf 141302345474209) (lf 141302345474209)) (lf 3211601) (lf 135801497747504))) (node (node (node (lf 86321394720901) (lf 630578720930889736) (lf 86321394720901) (lf 86321394720901)) (node (lf 1564823) (lf 8707854082677108604960) (lf 1564823) (lf 1564823)) (lf 7449747505) (lf 1008911879311720512)) (node (node (lf 50031738724379) (lf 990866690986868744) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 96764405776432) (lf 17114325167) (lf 17114325167)) (lf 68726792364093) (lf 1144031966519083094)) (node (node (lf 123708011454617) (lf 8707709956493916209164) (lf 123708011454617) (lf 123708011454617)) (node (lf 5839167513) (lf 6308888644) (lf 5839167513) (lf 5839167513)) (lf 3408169) (lf 98416626106394)) (node (node (lf 163834346553378) (lf 84667764604954) (lf 163834346553378) (lf 163834346553378)) (lf 130307497681061) (lf 3244383) (lf 135802303152188)))) (node (node (node (node (lf 1335429) (lf 16576790596) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 738678304382681120) (lf 11879702695) (lf 11879702695)) (lf 7047274537) (lf 3391869)) (node (node (lf 97317584773257) (lf 720650711867850760) (lf 97317584773257) (lf 97317584773257)) (node (lf 4228358203) (lf 846766897281597476) (lf 4228358203) (lf 4228358203)) (lf 2056439) (lf 7084387479601361141788)) (node (node (lf 51129505521677) (lf 5903651734897633214476) (lf 51129505521677) (lf 51129505521677)) (node (lf 7121298999747529801888) (lf 1062946276331208752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8658083961) (lf 990890333439754248)) (node (node (lf 99517413531813) (lf 1044912086343876620) (lf 99517413531813) (lf 99517413531813)) (node (lf 138553297895580) (lf 7382630470) (lf 138553297895580) (lf 138553297895580)) (lf 3359035) (lf 87968916832288))) (node (node (node (lf 1351813) (lf 129754385449040) (lf 1351813) (lf 1351813)) (node (lf 864788446778294416) (lf 9445525687243228184608) (lf 864788446778294416) (lf 864788446778294416)) (lf 893035) (lf 1008892088102420508)) (node (node (lf 810733705035399300) (lf 792708305771692040) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35738221977629) (lf 90167336108068) (lf 35738221977629) (lf 35738221977629)) (lf 16712114357) (lf 864786797510000686)) (node (node (lf 103914654638221) (lf 8117288045344570212364) (lf 103914654638221) (lf 103914654638221)) (node (lf 15570903176) (lf 103359462293564) (lf 15570903176) (lf 15570903176)) (lf 3547567) (lf 98415686500364)) (node (node (lf 1384489) (lf 1152998479011627020) (lf 1384489) (lf 1384489)) (node (lf 70925010329681) (lf 120953661784144) (lf 70925010329681) (lf 70925010329681)) (lf 3162439) (lf 98417297195044))) (node (node (node (lf 1188972293469052932) (lf 140746079191091) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 516147) (lf 87967239028768) (lf 516147) (lf 516147)) (lf 7449927727) (lf 109962840899630)) (node (node (lf 31338296188937) (lf 74772159954952) (lf 31338296188937) (lf 31338296188937)) (node (lf 9298010295745849426076) (lf 846773492338098224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1153058410315284664) (lf 1026930677881012270)) (node (node (lf 1318945) (lf 792710504794947596) (lf 1318945) (lf 1318945)) (node (lf 7852433477) (lf 103361475756092) (lf 7852433477) (lf 7852433477)) (lf 3277083) (lf 135799082172428)) (node (node (lf 128104984289445) (lf 792718201510559770) (lf 128104984289445) (lf 128104984289445)) (node (lf 17181712544) (lf 1062970465721352284) (lf 17181712544) (lf 17181712544)) (lf 3342673) (lf 990888681219186736))) (node (node (node (lf 94567664820356) (lf 9445363544462503018504) (lf 94567664820356) (lf 94567664820356)) (node (lf 2023575) (lf 87968312967200) (lf 2023575) (lf 2023575)) (lf 8657936465) (lf 125357748519012)) (node (node (lf 10404369013426501156891) (lf 74774173319176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738356162593) (lf 96763332050992) (lf 35738356162593) (lf 35738356162593)) (lf 139105067180253) (lf 1117019164847833190)) (node (node (lf 8265006124671624773776) (lf 76971183210508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1549291054145634328) (lf 140746078945348) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3195179) (lf 1044933530176258074)) (node (node (lf 103915728511117) (lf 84669777870874) (lf 103915728511117) (lf 103915728511117)) (lf 1062977070778040484) (lf 3391845) (lf 1062952878165819452))))) (node (node (node (node (node (lf 155653) (lf 1153024867290767420) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 84668704227354) (lf 130303739076749) (lf 130303739076749)) (lf 61029942616135) (lf 3285391)) (node (node (lf 1433759) (lf 693629113969360904) (lf 1433759) (lf 1433759)) (node (lf 4362543145) (lf 1153009474127904800) (lf 4362543145) (lf 4362543145)) (lf 7047094321) (lf 1135030261064368224)) (node (node (lf 102265185861787) (lf 990866692194926600) (lf 102265185861787) (lf 102265185861787)) (node (lf 96716463925156082222497824) (lf 96763332132912) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 141304224522429) (lf 9372081032898448162936)) (node (node (lf 11208532131) (lf 76973196476428) (lf 11208532131) (lf 11208532131)) (node (lf 53332555767837) (lf 127550328913988) (lf 53332555767837) (lf 53332555767837)) (lf 3408175) (lf 806234503990509600))) (node (node (node (lf 872488965) (lf 127555362160710) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 8560027928508030550048) (lf 4362477615) (lf 4362477615)) (lf 8121032745) (lf 1008911876090257472)) (node (node (lf 1269907) (lf 720650714552205320) (lf 1269907) (lf 1269907)) (node (lf 105016045559963) (lf 1062939679261229092) (lf 105016045559963) (lf 105016045559963)) (lf 2056371) (lf 963880281889751068)) (node (node (lf 103914654638235) (lf 693631314737446924) (lf 103914654638235) (lf 103914654638235)) (node (lf 565315) (lf 9445777897618454413360) (lf 565315) (lf 565315)) (lf 141304358772929) (lf 98415418392584)) (node (node (lf 8412490009117514285188) (lf 8707854071681992327180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12913153249393756520478) (lf 120953661784134) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3350935) (lf 1044933530578911264))) (node (node (node (lf 4765048839) (lf 140754065293392) (lf 4765048839) (lf 4765048839)) (node (lf 417811) (lf 846764698258341920) (lf 417811) (lf 417811)) (lf 68726792478821) (lf 837761899331797032)) (node (node (lf 954862087519273092) (lf 8707655911099364409352) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11658900734477227950108) (lf 1044925280483524644) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 991351) (lf 963875884916981824)) (node (node (lf 14832607389) (lf 6493992581253686394892) (lf 14832607389) (lf 14832607389)) (node (lf 181426532859970) (lf 103360401899580) (lf 181426532859970) (lf 181426532859970)) (lf 3260681) (lf 135799081926668)) (node (node (lf 57727112224777) (lf 720660609083113498) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510321697) (lf 140746079060048) (lf 6510321697) (lf 6510321697)) (lf 3162443) (lf 1044925281490239524))) (node (node (node (lf 7379382255801213173892) (lf 6051162634893771505672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515687) (lf 990879885126402080) (lf 1515687) (lf 1515687)) (lf 7449976913) (lf 109963243552820)) (node (node (lf 10805780617) (lf 74774173220872) (lf 10805780617) (lf 10805780617)) (node (lf 12953575611) (lf 9445579739234849751088) (lf 12953575611) (lf 12953575611)) (lf 8255135803) (lf 8265006138411358617658)) (node (node (lf 10625756967207516225564) (lf 8560081960708442816524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6376054807) (lf 120952453644356) (lf 6376054807) (lf 6376054807)) (lf 3244321) (lf 806234503587856410)) (node (node (lf 128104984289417) (lf 8707655920994969059354) (lf 128104984289417) (lf 128104984289417)) (node (lf 15504007331) (lf 1062977062791118952) (lf 15504007331) (lf 15504007331)) (lf 3178845) (lf 1062947930162167856)))) (node (node (node (node (lf 286727) (lf 120958292295748) (lf 286727) (lf 286727)) (node (lf 1062952877965025420) (lf 1153006175592775706) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1108013067185963174) (lf 3473779)) (node (node (lf 11879456909) (lf 693629115714191368) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 8117360116132747804708) (lf 16711622837) (lf 16711622837)) (lf 1007667) (lf 7896017195049270280216)) (node (node (lf 18143888236557) (lf 74774173433864) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1153018270220681264) (lf 106115691323553) (lf 106115691323553)) (lf 9335178535360133824700) (lf 806232303356608520)) (node (node (lf 1351717) (lf 76972122750988) (lf 1351717) (lf 1351717)) (node (lf 12839492374438441811996) (lf 127550731649092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375413) (lf 846764694902824992))) (node (node (node (lf 4630618117) (lf 120954265763920) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783081) (lf 792721499911225376) (lf 106114751783081) (lf 106114751783081)) (lf 128108474212521) (lf 756690508969213980)) (node (node (lf 10537345171) (lf 738665111048454152) (lf 10537345171) (lf 10537345171)) (node (lf 1126003273486450842) (lf 1044925280483328036) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8121131061) (lf 963880282023968798)) (node (node (lf 14832345243) (lf 9445426597056309575692) (lf 14832345243) (lf 14832345243)) (node (lf 1459221259480481796) (lf 103358791188540) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1157564759124410560) (lf 806232303625043980)) (node (node (lf 1368103) (lf 76973196689420) (lf 1368103) (lf 1368103)) (node (lf 6510338141) (lf 127550731649094) (lf 6510338141) (lf 6510338141)) (lf 3547567) (lf 87968312614944))) (node (node (node (lf 1237127) (lf 120958292443228) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 990879885126303776) (lf 1466515) (lf 1466515)) (lf 138554371768492) (lf 102266125287482)) (node (node (lf 14429659287) (lf 846751502105542664) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472861) (lf 1044925280886259748) (lf 139101174472861) (lf 139101174472861)) (lf 2023655) (lf 126457260376166)) (node (node (lf 52229017165851) (lf 8117306059743079727116) (lf 52229017165851) (lf 52229017165851)) (node (lf 6107586579) (lf 1153024867290447932) (lf 6107586579) (lf 6107586579)) (lf 3244301) (lf 1044933529236733964)) (node (node (lf 97318121824421) (lf 6493992588950267789338) (lf 97318121824421) (lf 97318121824421)) (node (lf 8657838161) (lf 129749754937424) (lf 8657838161) (lf 8657838161)) (lf 3293515) (lf 846773490995847216))) (node (node (node (lf 17985282052) (lf 630578719320277000) (lf 17985282052) (lf 17985282052)) (node (lf 1466535) (lf 87968312852512) (lf 1466535) (lf 1466535)) (lf 7449944113) (lf 1008908580776837178)) (node (node (lf 828750302635278472) (lf 74773099495432) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325103) (lf 96763332034608) (lf 12819325103) (lf 12819325103)) (lf 2072701) (lf 9371954901322555981888)) (node (node (lf 106113677910169) (lf 846753700323491852) (lf 106113677910169) (lf 106113677910169)) (node (lf 16510541974) (lf 7382548548) (lf 16510541974) (lf 16510541974)) (lf 3227941) (lf 98416626008090)) (node (node (lf 163831125229602) (lf 846761397710192666) (lf 163831125229602) (lf 163831125229602)) (lf 59930162274341) (lf 3342685) (lf 103366106054716)))) (node (node (node (node (lf 9518817198302440767492) (lf 129754385449028) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468967) (lf 8707908122574102265882) (lf 7449468967) (lf 7449468967)) (lf 7047274597) (lf 3539321)) (node (node (lf 88520417976457) (lf 6493974564656153624584) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 846766895268331556) (lf 16711622825) (lf 16711622825)) (lf 2007267) (lf 1026915283510263836)) (node (node (lf 51129237069837) (lf 1062924286232985608) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728417) (lf 990888682427482160) (lf 141300197728417) (lf 141300197728417)) (lf 140754603131070) (lf 98415418048520)) (node (node (lf 10773348927598900822020) (lf 1152998479011299340) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123160135106716) (lf 6308888646) (lf 123160135106716) (lf 123160135106716)) (lf 3408183) (lf 98417028677664))) (node (node (node (lf 11074084997) (lf 16576659536) (lf 11074084997) (lf 11074084997)) (node (lf 797232803100295312) (lf 792721501656055840) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117020816129196200) (lf 864776900026302492)) (node (node (lf 10537345157) (lf 8707601867903835865096) (lf 10537345157) (lf 10537345157)) (node (lf 68723839311931) (lf 90166262366244) (lf 68723839311931) (lf 68723839311931)) (lf 16980582645) (lf 1026930677478359080)) (node (node (lf 10805813389) (lf 720652910756888588) (lf 10805813389) (lf 10805813389)) (node (lf 1468229558381068294) (lf 1062952873400762428) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 3195139) (lf 846775145632071692)) (node (node (lf 15503515811) (lf 9445777877827245113356) (lf 15503515811) (lf 15503515811)) (node (lf 6510338129) (lf 120952588042320) (lf 6510338129) (lf 6510338129)) (lf 3260741) (lf 98417297096740))) (node (node (node (lf 1188972292462395396) (lf 129754385465452) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12416622757) (lf 87968312754208) (lf 12416622757) (lf 12416622757)) (lf 7449960551) (lf 125355869470820)) (node (node (lf 7895918115861830975622) (lf 846751504118808584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9298023808194401697964) (lf 1153011673151160356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 141303956185273) (lf 1008923975818674262)) (node (node (lf 10671579287) (lf 738667312084975628) (lf 10671579287) (lf 10671579287)) (node (lf 1744981) (lf 9445723861019995635772) (lf 1744981) (lf 1744981)) (lf 3391763) (lf 76973196337164)) (node (node (lf 128104447402121) (lf 8707601877799440515098) (lf 128104447402121) (lf 128104447402121)) (node (lf 17181712604) (lf 1153042459476607068) (lf 17181712604) (lf 17181712604)) (lf 3244369) (lf 98418102419504))) (node (node (node (lf 95118293082253) (lf 8559919828922833928200) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 990879886334459936) (lf 2023615) (lf 2023615)) (lf 8657936489) (lf 1026926277821235264)) (node (node (lf 50031738707987) (lf 74773099577352) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325151) (lf 1153018270220582960) (lf 17114325151) (lf 17114325151)) (lf 114852675792889672658419804) (lf 1144037464077221984)) (node (node (lf 123708011454609) (lf 846753703142064140) (lf 123708011454609) (lf 123708011454609)) (node (lf 8120967255) (lf 127550328799300) (lf 8120967255) (lf 8120967255)) (lf 3424553) (lf 135800021450778)) (node (node (lf 103915728511141) (lf 990876586591420442) (lf 103915728511141) (lf 103915728511141)) (lf 130307766132901) (lf 3277151) (lf 990895278289027123)))) (node (node (node (node (lf 1204359) (lf 140749501890628) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 738678304516898848) (lf 12819243183) (lf 12819243183)) (lf 66527500754985) (lf 3416479)) (node (node (lf 792721505079361672) (lf 720650712538939400) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4094124059) (lf 90164651655204) (lf 4094124059) (lf 4094124059)) (lf 2023651) (lf 900822190524940316)) (node (node (lf 51131384602653) (lf 6493947545257412608012) (lf 51131384602653) (lf 51131384602653)) (node (lf 9445602264933595545776) (lf 96764405989424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8658083937) (lf 1044933528968298504)) (node (node (lf 125905424130181) (lf 1062926485121794060) (lf 125905424130181) (lf 125905424130181)) (node (lf 69825364451415) (lf 140746078945350) (lf 69825364451415) (lf 69825364451415)) (lf 3178813) (lf 135800424103968))) (node (node (node (lf 1105927) (lf 135805524607056) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 846764695439769632) (lf 1466419) (lf 1466419)) (lf 7449960547) (lf 109961767157790)) (node (node (lf 954848893111255172) (lf 792708306576998408) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 68723839311925) (lf 1153011673150914596) (lf 68723839311925) (lf 68723839311925)) (lf 16980549861) (lf 1008905284121002036)) (node (node (lf 121506840682637) (lf 720652912501719052) (lf 121506840682637) (lf 121506840682637)) (node (lf 15570903176) (lf 990895278289109052) (lf 15570903176) (lf 15570903176)) (lf 3383707) (lf 135799081844748)) (node (node (lf 26940786663433) (lf 6051252716781923729434) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332689952801) (lf 1153042459476590672) (lf 53332689952801) (lf 53332689952801)) (lf 3211591) (lf 135800692539428))) (node (node (node (lf 84122371432583) (lf 140749501890670) (lf 84122371432583) (lf 84122371432583)) (node (lf 417831) (lf 1044923081460072480) (lf 417831) (lf 417831)) (lf 8523735087) (lf 963865987433283630)) (node (node (lf 2214797321) (lf 990866690986770440) (lf 2214797321) (lf 2214797321)) (node (lf 9298023808193998979228) (lf 8117414165925346115632) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1121531563521933496) (lf 1035937877135769646)) (node (node (lf 18144022470681) (lf 792710504929165324) (lf 18144022470681) (lf 18144022470681)) (node (lf 14832804051) (lf 1153024867290562620) (lf 14832804051) (lf 14832804051)) (lf 3293467) (lf 1153019920293822476)) (node (node (lf 101716168319113) (lf 792718202181648410) (lf 101716168319113) (lf 101716168319113)) (node (lf 6913040483) (lf 1062977062656868446) (lf 6913040483) (lf 6913040483)) (lf 3178841) (lf 990890336124108848))) (node (node (node (lf 94568470151309) (lf 5903651732698609958920) (lf 94568470151309) (lf 94568470151309)) (node (lf 9076653869361316282518) (lf 1153009474127773728) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8657936433) (lf 136352864796792)) (node (node (lf 10404369013426366930962) (lf 1152996279988125704) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221944865) (lf 1062946276331012144) (lf 35738221944865) (lf 35738221944865)) (lf 139105067180221) (lf 1144040762612105318)) (node (node (lf 8265006124671490523280) (lf 990868890010025996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6376104027) (lf 120952588042308) (lf 6376104027) (lf 6376104027)) (lf 3244331) (lf 1062947928685772826)) (node (node (lf 130304812916909) (lf 84667764621338) (lf 130304812916909) (lf 130304812916909)) (lf 1099005867797004452) (lf 3457381) (lf 103361475477555))))) (node (node (node (node (node (lf 286725) (lf 12013060164) (lf 286725) (lf 286725)) (node (lf 130304812884109) (lf 1044919782925271066) (lf 130304812884109) (lf 130304812884109)) (lf 61029808365639) (lf 3482023)) (node (node (lf 95668115996806) (lf 693629114103578632) (lf 95668115996806) (lf 95668115996806)) (node (lf 3825541145) (lf 6936768495413189017636) (lf 3825541145) (lf 3825541145)) (lf 8657707057) (lf 1144037460319125600)) (node (node (lf 102265051635858) (lf 9445723832432693313544) (lf 102265051635858) (lf 102265051635858)) (node (lf 96718788228421268288241712) (lf 1044931877553176624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104664527069) (lf 129754385539180)) (node (node (lf 15235063971) (lf 1152998479011282956) (lf 15235063971) (lf 15235063971)) (node (lf 12839492374438441861204) (lf 129749620604996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3440943) (lf 1112479278651703328))) (node (node (node (lf 2483101701) (lf 129754385449030) (lf 2483101701) (lf 2483101701)) (node (lf 4362477609) (lf 8707601881097975398432) (lf 4362477609) (lf 4362477609)) (lf 128108608659657) (lf 1144037459110920259)) (node (node (lf 1728659) (lf 9445453616455050592264) (lf 1728659) (lf 1728659)) (node (lf 138001394393243) (lf 90167336009764) (lf 138001394393243) (lf 138001394393243)) (lf 1859763) (lf 1008916278163537948)) (node (node (lf 121506840682651) (lf 8559982881516640485388) (lf 121506840682651) (lf 121506840682651)) (node (lf 581699) (lf 1062946276465541168) (lf 581699) (lf 581699)) (lf 141304224751809) (lf 1153019920025387016)) (node (node (lf 8412526037914533249156) (lf 990868891218182156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12913288357932669026334) (lf 129749620604998) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3375425) (lf 1112516662047604768))) (node (node (node (lf 1122439) (lf 1044956071842349148) (lf 1122439) (lf 1122439)) (node (lf 1482931) (lf 9445579730438756728864) (lf 1482931) (lf 1482931)) (lf 1639378441399517284) (lf 864783497096069160)) (node (node (lf 5838675991) (lf 792708308590264328) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138605) (lf 1062939679261442084) (lf 106115557138605) (lf 106115557138605)) (lf 974951) (lf 1008911881190768704)) (node (node (lf 121508719730829) (lf 738667309266403340) (lf 121508719730829) (lf 121508719730829)) (node (lf 22549364817) (lf 1044938474622943292) (lf 22549364817) (lf 22549364817)) (lf 3326217) (lf 990890333708189708)) (node (node (lf 31339370061833) (lf 8560009910810986151962) (lf 31339370061833) (lf 31339370061833)) (node (lf 70925010313297) (lf 1062977062656868432) (lf 70925010313297) (lf 70925010313297)) (lf 3195211) (lf 1062947929356861476))) (node (node (node (lf 7379454313395251101828) (lf 6493884492663606050824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515671) (lf 87967239110688) (lf 1515671) (lf 1515671)) (lf 7449976881) (lf 1008905282241953844)) (node (node (lf 12416458905) (lf 1152996279988027400) (lf 12416458905) (lf 12416458905)) (node (lf 12953575599) (lf 96761721421872) (lf 12953575599) (lf 12953575599)) (lf 17114833147) (lf 9298167921729048674362)) (node (node (lf 10625756967207516225560) (lf 8707655913298387664908) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16510542034) (lf 6308806724) (lf 16510542034) (lf 16510542034)) (lf 3277089) (lf 792718200235491354)) (node (node (lf 128105521160329) (lf 792718204194914330) (lf 128105521160329) (lf 128105521160329)) (node (lf 1876069) (lf 1153049056546504808) (lf 1876069) (lf 1876069)) (lf 3195229) (lf 98418102747184)))) (node (node (node (node (lf 286739) (lf 12013256772) (lf 286739) (lf 286739)) (node (lf 1062952877763625100) (lf 990876586725834778) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135255501365414) (lf 3539315)) (node (node (lf 10805715081) (lf 8707556831907562078216) (lf 10805715081) (lf 10805715081)) (node (lf 12953526441) (lf 792723700679311396) (lf 12953526441) (lf 12953526441)) (lf 111830139851395718072385586) (lf 6862945485923151052828)) (node (node (lf 33537319477275) (lf 8707908112678497615880) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557171377) (lf 990888681353740336) (lf 106115557171377) (lf 106115557171377)) (lf 70927023726687) (lf 806234502379896840)) (node (node (lf 55528894308389) (lf 1044912086343794700) (lf 55528894308389) (lf 55528894308389)) (node (lf 139103322218709) (lf 129749754937412) (lf 139103322218709) (lf 139103322218709)) (lf 3391797) (lf 1112492472791433248))) (node (node (node (lf 4630814725) (lf 135804450734160) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 792721500045443104) (lf 106114751766697) (lf 106114751766697)) (lf 1117020816129425608) (lf 94568470151196)) (node (node (lf 14295441555) (lf 8117306057544056471560) (lf 14295441555) (lf 14295441555)) (node (lf 1548349) (lf 90167336026148) (lf 1548349) (lf 1548349)) (lf 8389566517) (lf 837764099965665320)) (node (node (lf 103914386186381) (lf 6051252709085342334988) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940565910645915652) (lf 103359462277180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1157564759124213952) (lf 1112477078286237708)) (node (node (lf 6912548903) (lf 1152998479011495948) (lf 6912548903) (lf 6912548903)) (node (lf 53332690051153) (lf 1153049056546455622) (lf 53332690051153) (lf 53332690051153)) (lf 3178821) (lf 98417029005344))) (node (node (node (lf 1368199) (lf 135804450881628) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 87967239012384) (lf 1482805) (lf 1482805)) (lf 15906668716) (lf 105564660170816)) (node (node (lf 14429642899) (lf 8117414143935113560072) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 9445777891021384646692) (lf 139100905971885) (lf 139100905971885)) (lf 2023639) (lf 136352865026168)) (node (node (lf 10805829787) (lf 738667311011233804) (lf 10805829787) (lf 10805829787)) (node (lf 14430150867) (lf 990895278423507004) (lf 14430150867) (lf 14430150867)) (lf 3260685) (lf 1112516660705427468)) (node (node (lf 92919941079177) (lf 738675005847797786) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223393) (lf 140746079191120) (lf 6510223393) (lf 6510223393)) (lf 3342667) (lf 846775148047990832))) (node (node (node (lf 17985404941) (lf 630578719991365640) (lf 17985404941) (lf 17985404941)) (node (lf 1466519) (lf 1153009474127659040) (lf 1466519) (lf 1466519)) (lf 8657952849) (lf 1135009370343440442)) (node (node (lf 1269787) (lf 1062924286098456584) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1044931877553078320) (lf 12819325087) (lf 12819325087)) (lf 70926889492541) (lf 1035945575461994582)) (node (node (lf 106113677893785) (lf 846753701128798220) (lf 106113677893785) (lf 106113677893785)) (node (lf 6510272597) (lf 140746078863428) (lf 6510272597) (lf 6510272597)) (lf 3309861) (lf 98416626024474)) (node (node (lf 163834346455074) (lf 8707709964190497603610) (lf 163834346455074) (lf 163834346455074)) (lf 64328208785445) (lf 3162463) (lf 103366106071100)))) (node (node (node (node (lf 1106053) (lf 135805524607044) (lf 1106053) (lf 1106053)) (node (lf 7449600047) (lf 1062934181837635610) (lf 7449600047) (lf 7449600047)) (lf 66527500755045) (lf 3187075)) (node (node (lf 97316510998665) (lf 6936696422425988169736) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 846766896207855652) (lf 16711622809) (lf 16711622809)) (lf 2007251) (lf 7084333436405832597532)) (node (node (lf 51131384569883) (lf 9445795890026731372552) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115288670369) (lf 9445723854422925869104) (lf 106115288670369) (lf 106115288670369)) (lf 140204511772862) (lf 98415418064904)) (node (node (lf 125905424130211) (lf 990868890010124300) (lf 125905424130211) (lf 125905424130211)) (node (lf 1135030266232471708) (lf 127550328799302) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3424567) (lf 87966299349024))) (node (node (node (lf 1155205) (lf 127555362160720) (lf 1155205) (lf 1155205)) (node (lf 864788446912544912) (lf 8707655924293503942688) (lf 864788446912544912) (lf 864788446912544912)) (lf 1117020815994978472) (lf 109961632940060)) (node (node (lf 14295474329) (lf 738665113061720072) (lf 14295474329) (lf 14295474329)) (node (lf 33539064504349) (lf 1044925280483409956) (lf 33539064504349) (lf 33539064504349)) (lf 16712114405) (lf 1035937876733116456)) (node (node (lf 12684894365) (lf 720652910891106316) (lf 12684894365) (lf 12684894365)) (node (lf 1900745) (lf 103361475543100) (lf 1900745) (lf 1900745)) (lf 3252619) (lf 98415686483980)) (node (node (lf 15503581351) (lf 1062926485256241164) (lf 15503581351) (lf 15503581351)) (node (lf 8657838175) (lf 1044956066809086032) (lf 8657838175) (lf 8657838175)) (lf 3293509) (lf 135800692441124))) (node (node (node (lf 9740061028098481635332) (lf 135805524623468) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685058213) (lf 87966299504672) (lf 12685058213) (lf 12685058213)) (lf 8523735147) (lf 139649520631934)) (node (node (lf 1253401) (lf 9445579717244617195528) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697948) (lf 846773491532791856) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1153058410315284712) (lf 1035951071141085280)) (node (node (lf 12819095707) (lf 9445471633052583362572) (lf 12819095707) (lf 12819095707)) (node (lf 5704933445) (lf 1044938474623057980) (lf 5704933445) (lf 5704933445)) (lf 3162395) (lf 98415686828044)) (node (node (lf 101716705222821) (lf 738675008666370074) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101296800) (lf 8707908158857985982556) (lf 15101296800) (lf 15101296800)) (lf 3260753) (lf 98418102501424))) (node (node (node (lf 774704907479523460) (lf 8707493781512778776584) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1368215) (lf 1044923081460269088) (lf 1368215) (lf 1368215)) (lf 7315726417) (lf 1135012668878323776)) (node (node (lf 10404224882845128286226) (lf 1044909887320621064) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1581121) (lf 96762392526896) (lf 1581121) (lf 1581121)) (lf 114852675792886373586534460) (lf 1035953272043389028)) (node (node (lf 7084274890716363292816) (lf 9445579719443640451084) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6510272537) (lf 129749620490308) (lf 6510272537) (lf 6510272537)) (lf 3522857) (lf 990876586591281178)) (node (node (lf 97318390243469) (lf 84668704129050) (lf 97318390243469) (lf 97318390243469)) (lf 134706081079461) (lf 3318163) (lf 990895284127760444)))) (node (node (node (node (lf 1335443) (lf 12013142086) (lf 1335443) (lf 1335443)) (node (lf 104465417232550) (lf 738678305187987488) (lf 104465417232550) (lf 104465417232550)) (lf 8121032805) (lf 3539325)) (node (node (lf 1204243) (lf 8117288043145546956808) (lf 1204243) (lf 1204243)) (node (lf 8254890043) (lf 90165322743844) (lf 8254890043) (lf 8254890043)) (lf 2023635) (lf 8264979100320919928860)) (node (node (lf 51131384569869) (lf 693631312992616460) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 1153018270220795952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8658083905) (lf 1112516660436992008)) (node (node (lf 125906229502117) (lf 76973196574732) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232909938719) (lf 120952588042310) (lf 52232909938719) (lf 52232909938719)) (lf 3195197) (lf 990879885126164512))) (node (node (node (lf 1543577607) (lf 7382630451) (lf 1543577607) (lf 1543577607)) (node (lf 434227) (lf 846764696245076000) (lf 434227) (lf 434227)) (lf 8255299691) (lf 963857191340261406)) (node (node (lf 954862087519273106) (lf 8117360100739585015816) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723570810909) (lf 8560280132286187012132) (lf 68723570810909) (lf 68723570810909)) (lf 16980549813) (lf 864793394579767354)) (node (node (lf 121508719763613) (lf 8560009903114404757516) (lf 121508719763613) (lf 121508719763613)) (node (lf 745539) (lf 103360401817660) (lf 745539) (lf 745539)) (lf 3178761) (lf 76971183071244)) (node (node (lf 26940786647049) (lf 6493974574551758274586) (lf 26940786647049) (lf 26940786647049)) (node (lf 70925010329633) (lf 127550328914000) (lf 70925010329633) (lf 70925010329633)) (lf 3227975) (lf 990890335318802468))) (node (node (node (lf 110510650499207) (lf 140754065293422) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123072213014) (lf 1062937480237989920) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69826438291503) (lf 1144009972528431150)) (node (node (lf 10805780631) (lf 74773099479048) (lf 10805780631) (lf 10805780631)) (node (lf 4362592315) (lf 846773493277622320) (lf 4362592315) (lf 4362592315)) (lf 1153058410315186360) (lf 8264979113515059462196)) (node (node (lf 10625612834976808796184) (lf 792710505600253964) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16443482325) (lf 8707908141265799938108) (lf 16443482325) (lf 16443482325)) (lf 3326235) (lf 806232304564568090)) (node (node (lf 128104447385737) (lf 8117360110635189665818) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181475939) (lf 127550731649118) (lf 7181475939) (lf 7181475939)) (lf 3211609) (lf 96763331895344))) (node (node (node (lf 94568470126724) (lf 6051225685288554807304) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362543157) (lf 8707908125872637149216) (lf 4362543157) (lf 4362543157)) (lf 7315529777) (lf 1008923973939626070)) (node (node (lf 87421711769747) (lf 990866691121184776) (lf 87421711769747) (lf 87421711769747)) (node (lf 70922862567473) (lf 96764405792816) (lf 70922862567473) (lf 70922862567473)) (lf 141304224719085) (lf 8265105231896812109908)) (node (node (lf 1335331) (lf 76972122734604) (lf 1335331) (lf 1335331)) (node (lf 6241869851) (lf 1044956066809086020) (lf 6241869851) (lf 6241869851)) (lf 3260715) (lf 84669777731610)) (node (node (lf 130304007577741) (lf 990876586591436826) (lf 130304007577741) (lf 130304007577741)) (lf 1099008066820260004) (lf 3359079) (lf 103366106398780))))) (node (node (node (node (node (lf 548869) (lf 12013142084) (lf 548869) (lf 548869)) (node (lf 846773498580074636) (lf 1062934181703188506) (lf 846773498580074636) (lf 846773498580074636)) (lf 108203214782563847118798886) (lf 3539313)) (node (node (lf 9731940489) (lf 693629114774667272) (lf 9731940489) (lf 9731940489)) (node (lf 12953526453) (lf 792723698934480932) (lf 12953526453) (lf 12953526453)) (lf 13577380159482921549872) (lf 1144040758854008934)) (node (node (lf 102265185853586) (lf 1044909887320735752) (lf 102265185853586) (lf 102265185853586)) (node (lf 96718788228421268019740704) (lf 1062946276331094064) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 139104664527037) (lf 806221308240166920)) (node (node (lf 15235080355) (lf 76971183226892) (lf 15235080355) (lf 15235080355)) (node (lf 12839366271999406669852) (lf 7382745156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178801) (lf 792721498770374688))) (node (node (node (lf 4630585349) (lf 120952453726259) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430824) (lf 738678307201253408) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 136904835899593) (lf 756688309945958424)) (node (node (lf 10403111059) (lf 6493992579054663139336) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 90165322760228) (lf 855787295844221082) (lf 855787295844221082)) (lf 1728691) (lf 9371954881531346681884)) (node (node (lf 10537361549) (lf 8707556834106585333772) (lf 10537361549) (lf 10537361549)) (node (lf 1459221260487139394) (lf 9445795912016963928112) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 141304224555201) (lf 806229005090111500)) (node (node (lf 8412526040113556504708) (lf 1044912086343991308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12913288357932668993566) (lf 7382745158) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3408193) (lf 1062947929088426016))) (node (node (node (lf 10134560903) (lf 1062970470351863900) (lf 10134560903) (lf 10134560903)) (node (lf 1532083) (lf 87965628399648) (lf 1532083) (lf 1532083)) (lf 139104127590573) (lf 109962438246440)) (node (node (lf 5838659603) (lf 9445525674049088651272) (lf 5838659603) (lf 5838659603)) (node (lf 139101174472885) (lf 90167336222756) (lf 139101174472885) (lf 139101174472885)) (lf 2040055) (lf 116561655726164)) (node (node (lf 1302559) (lf 738667309400621068) (lf 1302559) (lf 1302559)) (node (lf 5839167571) (lf 1062952873400860732) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 98415686696972)) (node (node (lf 89464347826477860678582308) (lf 8707583863400931000346) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 53332555735073) (lf 127550731649104) (lf 53332555735073) (lf 53332555735073)) (lf 3244363) (lf 90167335870500))) (node (node (node (lf 1155085) (lf 6936606350433440595976) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 1044923081460154400) (lf 2023609) (lf 2023609)) (lf 8657952873) (lf 864793392700719162)) (node (node (lf 12416393353) (lf 74772159971336) (lf 12416393353) (lf 12416393353)) (node (lf 12953575583) (lf 96762392510512) (lf 12953575583) (lf 12953575583)) (lf 16980598971) (lf 8265105220901695832128)) (node (node (lf 10625756967207516209176) (lf 792710507613519884) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 135254360342678) (lf 127550328717380) (lf 135254360342678) (lf 135254360342678)) (lf 3326241) (lf 806241100657721370)) (node (node (lf 6789194545579406164104) (lf 9445525683944693301274) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 59930430971973) (lf 3244381) (lf 1153019922709741616)))) (node (node (node (node (lf 548883) (lf 16576659524) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 990876587799576602) (lf 1433647) (lf 1433647)) (lf 135255434215590) (lf 3252619)) (node (node (lf 11879456905) (lf 693629116787933192) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 8707655926492527198244) (lf 12953526425) (lf 12953526425)) (lf 2023669) (lf 109962706780188)) (node (node (lf 51129505521691) (lf 1044909887723470856) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557105825) (lf 8560280138883256778800) (lf 106115557105825) (lf 106115557105825)) (lf 140754603163894) (lf 806241099449761800)) (node (node (lf 10773132748219717271556) (lf 1062926485121712140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 139103322218653) (lf 140746079191108) (lf 139103322218653) (lf 139103322218653)) (lf 3522869) (lf 98417028661280))) (node (node (node (lf 9463472261) (lf 12013256784) (lf 9463472261) (lf 9463472261)) (node (lf 97318390276241) (lf 792721500716531744) (lf 97318390276241) (lf 97318390276241)) (lf 1117020816129425576) (lf 810733704497758236)) (node (node (lf 12147990675) (lf 738665111987978248) (lf 12147990675) (lf 12147990675)) (node (lf 35738222026805) (lf 1153011673150832676) (lf 35738222026805) (lf 35738222026805)) (lf 7852564565) (lf 864785697729937448)) (node (node (lf 121506572230797) (lf 6493974566855176880140) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468229559387742274) (lf 990895278289092668) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1157563659344150720) (lf 806234502648332300)) (node (node (lf 15503532199) (lf 8707908114877520871436) (lf 15503532199) (lf 15503532199)) (node (lf 70925010329693) (lf 129749754937414) (lf 70925010329693) (lf 70925010329693)) (lf 3195205) (lf 135800424349728))) (node (node (node (lf 1122313) (lf 7382745139) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136882) (lf 1044923081460056096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16913375404) (lf 13423181968)) (node (node (lf 10671546503) (lf 846751503045066760) (lf 10671546503) (lf 10671546503)) (node (lf 139100905906333) (lf 1062939679395774500) (lf 139100905906333) (lf 139100905906333)) (lf 8658034793) (lf 139651399909502)) (node (node (lf 10805829783) (lf 8560027917512914272268) (lf 10805829783) (lf 10805829783)) (node (lf 14430134419) (lf 8707854098070271393852) (lf 14430134419) (lf 14430134419)) (lf 3293453) (lf 1062947927746248716)) (node (node (lf 97318121824393) (lf 738675006653104154) (lf 97318121824393) (lf 97318121824393)) (node (lf 70925010214945) (lf 1062970465587019868) (lf 70925010214945) (lf 70925010214945)) (lf 3178833) (lf 98418102403120))) (node (node (node (lf 147336437276676) (lf 8117197971152999383048) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564839) (lf 990879885260718112) (lf 1564839) (lf 1564839)) (lf 8657952817) (lf 109964048859200)) (node (node (lf 17044376608787) (lf 74774173237256) (lf 17044376608787) (lf 17044376608787)) (node (lf 17114325179) (lf 1062946276330995760) (lf 17114325179) (lf 17114325179)) (lf 70926889361469) (lf 1117010368754810966)) (node (node (lf 123705863905425) (lf 846753702068322316) (lf 123705863905425) (lf 123705863905425)) (node (lf 8120885333) (lf 120952453726276) (lf 8120885333) (lf 8120885333)) (lf 3375401) (lf 84667764465690)) (node (node (lf 163834346553390) (lf 9445579727140221845530) (lf 163834346553390) (lf 163834346553390)) (lf 107598678076773038304280612) (lf 3211615) (lf 103366106153020)))) (node (node (node (node (lf 1204357) (lf 12013387844) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 6493992592248802672672) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 57731273498665) (lf 3219847)) (node (node (lf 97317584773261) (lf 720650711733633032) (lf 97317584773261) (lf 97317584773261)) (node (lf 1531963) (lf 8560136017098110894116) (lf 1531963) (lf 1531963)) (lf 2007219) (lf 8264952078723155656732)) (node (node (lf 33537319477261) (lf 1152996279988371464) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197630113) (lf 1044931877553291312) (lf 141300197630113) (lf 141300197630113)) (lf 2105473) (lf 98415418146824)) (node (node (lf 99517413499043) (lf 76972122832908) (lf 99517413499043) (lf 99517413499043)) (node (lf 138553499295900) (lf 129749620490310) (lf 138553499295900) (lf 138553499295900)) (lf 3522871) (lf 98417028759584))) (node (node (node (lf 11074117765) (lf 135805256138832) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912512144) (lf 792721502729797664) (lf 864788446912512144) (lf 864788446912512144)) (lf 7449976939) (lf 963856091828633628)) (node (node (lf 14295441541) (lf 6936768480020026228744) (lf 14295441541) (lf 14295441541)) (node (lf 68723570860085) (lf 1062939679261327396) (lf 68723570860085) (lf 68723570860085)) (lf 16712114389) (lf 1117002670025932840)) (node (node (lf 14832378013) (lf 720652911562194956) (lf 14832378013) (lf 14832378013)) (node (lf 1646728) (lf 1153024867290349628) (lf 1646728) (lf 1646728)) (lf 3318163) (lf 135799081828364)) (node (node (lf 8486285992611741450374) (lf 9445795892225754628108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510338081) (lf 1062970465587003472) (lf 6510338081) (lf 6510338081)) (lf 3342661) (lf 98417297113124))) (node (node (node (lf 1188972293469052934) (lf 1153051258992459884) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9002857885867424759972) (lf 990879885126320160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523735143) (lf 864786795630952494)) (node (node (lf 18143619768329) (lf 74771488866312) (lf 18143619768329) (lf 18143619768329)) (node (lf 9298023808194401632412) (lf 846773491667009584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9445854497302812360888) (lf 1144037462198173792)) (node (node (lf 855771900802187414) (lf 6936768482219049484300) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6241820741) (lf 1062952873400975420) (lf 6241820741) (lf 6241820741)) (lf 3195163) (lf 76973800800268)) (node (node (lf 97318121808009) (lf 792718201376342042) (lf 97318121808009) (lf 97318121808009)) (node (lf 140752589652128) (lf 1044956067211837532) (lf 140752589652128) (lf 140752589652128)) (lf 3293521) (lf 135801497845808))) (node (node (node (lf 85771571798148) (lf 630578722004631560) (lf 85771571798148) (lf 85771571798148)) (node (lf 2023591) (lf 1062937480238186528) (lf 2023591) (lf 2023591)) (lf 7315726385) (lf 117661167124566)) (node (node (lf 10404368998033204142098) (lf 1062924286098538504) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738356260897) (lf 990888681219342384) (lf 35738356260897) (lf 35738356260897)) (lf 141304224768237) (lf 1117018065336205412)) (node (node (lf 8264866511433774596240) (lf 76970512121868) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6510256153) (lf 7382630468) (lf 6510256153) (lf 6510256153)) (lf 3162411) (lf 990890334647713818)) (node (node (lf 130304007577765) (lf 1062934181703090202) (lf 130304007577765) (lf 130304007577765)) (lf 1099008067021611234) (lf 3375461) (lf 1044938479656304700)))) (node (node (node (node (lf 89070240841860) (lf 120958292295750) (lf 89070240841860) (lf 89070240841860)) (node (lf 1450033) (lf 8117306070738196004896) (lf 1450033) (lf 1450033)) (lf 7047258153) (lf 3383707)) (node (node (lf 10109185075051814371347) (lf 720650713478463496) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4228341787) (lf 90166262267940) (lf 4228341787) (lf 4228341787)) (lf 2023603) (lf 900825489059872796)) (node (node (lf 10805813403) (lf 693631313126834188) (lf 10805813403) (lf 10805813403)) (node (lf 9445602264933595480224) (lf 8707908134668730171440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8658067521) (lf 1062947927477813256)) (node (node (lf 6641602578041397330052) (lf 1152998479011381260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69825364418591) (lf 1044956066809086022) (lf 69825364418591) (lf 69825364418591)) (lf 3277117) (lf 990890335050367008))) (node (node (node (lf 2617319431) (lf 12013387856) (lf 2617319431) (lf 2617319431)) (node (lf 483379) (lf 846764697184600096) (lf 483379) (lf 483379)) (lf 909419) (lf 94569275457576)) (node (node (lf 954862087250788484) (lf 792708307516522504) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11658630518499585720348) (lf 8707854084876131860516) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16443547861) (lf 1008908582655885370)) (node (node (lf 12684861581) (lf 8707583855704349605900) (lf 12684861581) (lf 12684861581)) (node (lf 876611) (lf 1153024867290366012) (lf 876611) (lf 876611)) (lf 3211529) (lf 98415686582284)) (node (node (lf 57727649128485) (lf 720660607338283034) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510321745) (lf 129749620605008) (lf 6510321745) (lf 6510321745)) (lf 3260743) (lf 1044925280483172388))) (node (node (node (lf 110510650499205) (lf 5682227753418909384712) (lf 110510650499205) (lf 110510650499205)) (node (lf 1515699) (lf 87968312770592) (lf 1515699) (lf 1515699)) (lf 7449976937) (lf 837768496401563700)) (node (node (lf 10268893321) (lf 1044909887320522760) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 8560136023695180660784) (lf 4362592287) (lf 4362592287)) (lf 8389615675) (lf 8265006135112823734324)) (node (node (lf 10625756950164884652056) (lf 8117360102938608271372) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 134155184283858) (lf 1062952873535307836) (lf 134155184283858) (lf 134155184283858)) (lf 3178785) (lf 1112477079225761818)) (node (node (lf 101716705222793) (lf 792718203121172506) (lf 101716705222793) (lf 101716705222793)) (node (lf 15504023779) (lf 129749754937438) (lf 15504023779) (lf 15504023779)) (lf 3227993) (lf 98418102616112))) (node (node (node (lf 1187975) (lf 6493947543058389352456) (lf 1187975) (lf 1187975)) (node (lf 3825639465) (lf 1044923081863004192) (lf 3825639465) (lf 3825639465)) (lf 8657903697) (lf 1035945571703898198)) (node (node (lf 837756402579759250) (lf 8560280116893024223240) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 70922862567457) (lf 1153018270220599344) (lf 70922862567457) (lf 70922862567457)) (lf 141304224653533) (lf 8486511197877514797142)) (node (node (lf 303139) (lf 1044912086343778316) (lf 303139) (lf 303139)) (node (lf 6376087579) (lf 1062970465587003460) (lf 6376087579) (lf 6376087579)) (lf 3309867) (lf 98416626352154)) (node (node (lf 103915460010125) (lf 1153006175592693786) (lf 103915460010125) (lf 103915460010125)) (lf 1099008067021611172) (lf 3244397) (lf 135802303397948))))))
set_option maxRecDepth 524288 in
private def p23329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ea300cb470c020f445a58461169118065a386010c0711945a44601826e2d1c56c8b4908c22d2c18b809102f117ee00e80b88bf310e42988323165917d60e781df04f517b619285308b57002c0f64535848e31f2268c32318d113161918534898713143004407898a101a194c32306510cb6191832c864f0c8c193432b86460caa199c4c309a10cbe192832e86630c941994305864a0cc216ec2dd0609168e08f8c5c89cf091c27345758b5615d22c0c5a30b0115762d1855c8aa7185c2a940138c2e004a2b4c6170ad1178630285fa813f186c04f45df8c3618622e5c61b0bf116862fa85a08b93180c2f045c78c1e177a2dec60f0b7914c630a8530869f18541a745c58c2a17b2246c60d0919170e305848c868717241a145938b8e0d0a2a9c5c5068514ce2e583428a63170c1a1425d8b26097204fc553013d004e2998012869f14c400940cd869e033214ac4c7052914562638c14835f132c0d742ab848e0aaa289c4c90a29136e26384da89ab131c26a44298992144a207c4cb081d10262658408881b132c2064189849206221b2c4cd06c90dae266836a881710a420545f38c0617ca658c5af0a7d08ae04880e318fe077c0e78c35045605d20dbc219036d0c2e048814d020205e400d80a706160c54042821904f532be1b08b42845730d4048830b045609ec02580848a93185c2a44cad8072068a29ac02b07d614d22a4c54900d501260238048995710042184049809209ea654c5d10c2e15240364c17982e071a653c02f00ed32961b880508a8b168c2a24ca389e20e22650c0411875327e06d83c302cd18260208c788353097424686090b2506860d48019034132760a9827a9937003407d4c99805614d264bc3b718b132560f2827a98d7325408b8c6a992b24dc08889c0992714dc2ad459784ba16ac2cb4c91853619aa2abc6170aad323e647811502362702647ca63021a2802646c28d063117960b385a78b4e1792219c43508660f7c2074c8b841e06e41134c89866e10c234fc3370d3d321e1ad84a8990b00cc0ee81a8990714fc640c6170a9131ee63d80688bd317a430185b2941b28344d0811512452836088811d141931760a68c228aef31742bb4c7f808a00c40304c7d89ce0e5a63dc5490c2e14fc63cc0db00a131de06d816498df31bc07d4c75806a049c05180c098e70a6c4434c718536282a637c00d03e131b600281f098d704344904c47821a311a634c02b07ce14d2633c3c3070d319606d805698c7052c2a0c3b701b6057a02cc60f0a82015e02c800100ad318608e8c5f86ae21ea62ec6150b59157e2d785608553091c15445558aaa18542af4c5b810e16522b3c5a30acd316617d816298af04dc1c94c5581aa02ea273c4e70551314e1db80db02cd314609080768b3b185c2ce4c31986215da627c28f063131361d783889897039c13d4c4981c6018a2cfc6030b3d311e14d82c08aa3168c2a84c45822201b22b2c6030ac9310e30b85e486d313341b44c4182360e2261fc089027601da61ec02300d530ee01180528ab3180c2ac4c39877e30de1e68a4a846307cc1184bd38496092400f4a6f877e0f3453745898bea16221e0c3c1186e0ecc1df8bd2986f0f045dd83ab17850f061da83cb07822eca61ac14f02a209ea300c1ad080d0d9e2fa8600819b03341b3451189920bbc28842a7848e0a9a619c17f17d130c630a853c8b9b17341a14c2f864600ac1a28329185b16bc2e84c2b805630a60358345184f15442d185d8854f0bb415344d9898e1362612c60f0a8112ce26384b28b1b163412742a1847e0a825fac59900d516be30b85ae97e72fac2a3487b86461846015861100d1187e191806b0c230ca42ccc5510b4616da2c7c61f0b3115be089887a8a73071c12e8bf30add143e29c858e849f08f412744e5899213942874591848e16422d4c5490b4f185c2b0459185c60a9a26bc4c709720a2c26b458d8b4e186c2c6451189d21442128cbf504a114ee29d859104b915ce2d486110ae517f630f85fc9833128c13d4257848a095a60bc5fd0c3e15ba0dbc183036d12d612382a9093209ea249c24709ce0aaa205c4c7096a30621ffc247054d0fe62638c1687c7132c0d983e308150c861fc849307fd0c7e1908261063d2fb61a1806f17da170a611c0a3020112fe25f83f6984304cc60f40b5816a307e01a8076983b080c01b80788bff17fc2d8c60f0b61165601a814100ed16162d786170bb9137610b825d0b0a18442ca4293898e0a4c26e4491892212841af4c1b83ea01e20d7c1af0819306614984da852b0a5426e4c17852a136a60ac4b509a9304e6078c118c2a15da607c3230a8e16b4194835300de04241cc4c0d86460f9c013832a8a6b01ac2a585350b620caa605c54d1813180c2f44c0786460fac1954c0586460fac016832a8aff00940e180528a6f14dc2bf4c03805a0c8c1958193180316d42b6c5f50ad915e630b857897d300a45f4806a97ff00b45fec1bd17f701040294bf9887e08440f644b3896613620dfc02d037e0fa40c84bf783c60192304c61b0c1116e630a85b897eb09742c58bf38c3e16425f8c1d700c92fbe2bb8bed8c2a151a070c0e104f52fae30a855497d306442a5856b8c1e15aa059c0ab0166007a0cdc4cb035e09ea0cac1950336007a5f3c41307b60fba182c27d055e0c12203c3db080d) (q (ReplayFast.packedGroup 6 0xb8426e4cc186ae0ccc0018cc09abb16f42c94d5b8bc617e2643c35d190d35660ce82569aaf10e42a94d55887207b2691c1051a460402199c3330651354e0978076866717a4074428185020cca6a8c5770655353e17a82369a9b0bb40824c678b8a0e8a5f6c095169307f403c4b4798120d0a4b6c36d060918de3008b428bf30d5c633453592da17e401480e5147a18dc084810b023227ac5a080a3020204140aa8b2d098a2d1c29a83d909fe01ac1cc854b06a6177231bcb4916862ce4192896d0bf218dc5a0837b17d918de5a18b391a9a27ac0958c2302a602041b583610c6d35365a48b43064a25b42fc837f17db00a421f8bec9a97054c0aa85f51a8b09ec0738c7e81a303441b54d3b86c21616194858506f132560e98c9499830df469b83b117d6330268fc37f0a612d16051801f030609ec0aa8a93843602123f8c10b06fe052c1d185ef0be2155c2de80f700120c122fcca93168a17e46a247ef98ba09ea2fcc0a316722cb469d87ef0fe2347c084810102a605542fc4d1f92da352c68f8b409a97028c0958101010218d26a3c17d17f13516596896d0056039451e89eb021601a459c83250aa235125a2c96d165a2ce40728a3d168a34e608c8d1e968b2a4c4b680e5147a2d0469c8109021627ac61180a302a605540828b45168e14d419a83d91a670fcc67745f980660114040801f030609ec07385f8968b2cb469d8033008a1fbc3f88081003e34cc0c18b4504f6039c3014d39968225b45498b2d00562ce41928d3b0066039451e861100d20d4c2a685651a8e04ac0518c23072602ec0a383a91a7135260058bf89a8f2cb44b6802b00d2154459c83251a8a27aa307c045011e183a6a2cb4316920dfc6a1c43f0b9935061b8815e97e300cc022808f17e103a61d880e89a7f04ac69ec0a3020934ee4b688cb0046039451e8b4316721806304804106c2180269cc0d502bd315604e8c549a6f052c1bf80f69a6b10fc0f64c9d82aa3272699c4d112d934c60518d27184534be0d68c170985347e1928d1e9a5b2fbc0364d2b99061822694c0df04f51416282835d0731349e1cc81051a470bb42734d2183862fea68dcd1100d1039666580e48c3300d403e45e1840600dc03e41bf837e15b42da8cd88a4f025c0fe807a81cb1864071861901ca01140468d2089b313fc259417789721362072c61901c6186404680451a46178407287ef0fe2346c69381e503a610ac61a808502ea149c0bb4d278c32023463f46038066180a691c61901c6348a692c36108061bb2691c619011a011419a8d218062018a68fc3570c21149e172831b0a4e112268ec3d1072d346e30c85e10fde1fc41154d1988060cba68bc02b1a2b0fa4689c06b1a2316641954d0f81c6183a686c4ff089d331e1b083048c3325b430c88ca995f10fc61e85510b99186659c8caf16822d240118325198e16b430c4caf9692008c59c8041165a32bc18285bb0b7e16bc2f9832906a6168c4f585e107262d0c1d483d106fe0e842868b4a99ff008c67f4d0b87ca0caa684c5530bdd341e21f85529a0b06e40294d038662106465044d985161362680c1bd19e733cc6504cff86ae0ca42db85511879030e01181bd187a153c2a5856d184a16c461d80570652002c06a8353031e093405ec0c3002e02f267ec1bd19f730f46418c3a99f3320c0354cc7998e33de21f853099eb2ffc679cc83187933c60a38cc482d30234022816902a2053c2fa806099df13fc2244ced805205fc675c06f19d32fbc5fc45e182661782274cc1119bd0bbe17784e90a251786596896d0212317c09b8b408b870fbc2f085c299cf2fbc0f64ce58ab20d0a671c37d01f503a61bd838681c303a40704cc986f63322670c55100d1337e2a3806899bb0c141948cdb8b7216b266cc3e90655335e1f9844c99ab152c6128bfa99a70e8c2f985be99a316e429e4cb9804e16c46344cb7806a030256cc03703ea01d2301c1dd00c117762d8832881cb33445a08b47165a0c8c2ee8b43029a27ac1bf84390b2616c40728a93005a0fac65b40e5997203944b68089168e00d403a81f50c062b62668c0e512da333e0448594999b05fc0f6409381263082665c089184133261d58386996332c419546018a7a179e2dc83048bbb03944b68b47169210dc044860116822ce4192846108ca2d2c56c83170bce0424663817902ea2cb41d480d516860d5c1b085530bba0de22f3cb49168e119456c846116960c5c072896d01122ce43008b411972331c0bc8175165a0ea406a8b4306ae0d841c383790b8e179a663c37b168533161078084998732f40f64cc18bc60e1a65fc04900c132f62c085cc9977076411c4cb981ca04cc4b6461998d22cb22fcc1db18fd039607285f9028e151c0a6861913d532ce1e981768c2b107c02945f9968e17e45a08b49086e119456c8cb30c2a01bc0848113184627aa659ccb30a8d32de1ab832c996b05f465646198bf22d040898b4708721862659cb43167217b61bd85ec8c2b024401080230052232c54980450c2931f60158c6986ae0ca262ec183003d305618b82368c332fac1be861901ed186e5f5837d01f6186600785308c2f100c198460f8066183a30ac0e30c1f075c030460d852e07c2305c02300d1181601583288bf303943008b470a8e05345a189eb06fe17e2072c06b00562cb206ec0dd01ca) (ReplayFast.packedGroup 6 0xbe65a58e1b05f216545a942f985f217445228c43166e385c2fc89ee85f30be446a802f068a371426a83bf16a5386e17c808711a9386623880e49c2f0be446a8dbb810e049c65342f99b7625d417c8a459996291270ac357199136ee5a58b37004e27ac59f4d279972152a5f4c3ad06892d6e1a9861e967f36fc5ad4ae3804e344a17ccb37004e0be43048b3e90070f346de42f9966e0be44ba802719f100ee01d8c7890030dec1c445978232317a270c25301d512360bf83e917d10be617c8b4a87bb16dc2a2860885f30f346dd8b53166e0d142e885af1bb60d4c1b189ef05f22d6a1b1c1410146349c6c542f9966e0d146dd8b530b2a17442d78ddb004e0cac25785d90ace174c61285cf0b8a0c8c400880306fe052c2a983a3074a022c1ee834709c22b8c24680db18f20d8c02b8165007e071417c85969b770f1c6dd4e13804e36426ddcb3706ae36ea228c20308a136ee6dd8dda89ab30fc52244b7896e1352708cc250ba63692707c5d31b8938360208cc69c1701042a38e098b72331a6d8cc811b613006600832a9c0f0d341b24e0586f614c266accd500d505ae0b5828e8c6f0a6c21f86369c07028c07f4e01812e3072288c4290a220ba416b458f8a9e01aa2c5c58f0b15326e12a81a68a4b0a1c25ec4bd04ad12ce292829109650bc6178842883df30445f581ef03d60d0464d44b987ca12aa145c4b905150c1e173831c838f0a0c18381c685170a2c26d4dff851612e412b4dfd859a0e626fdc111053601bc1618df98b3e15326fbc20f046d37d627f820a9be7142422743f9896e0fe26f8c37d0536378464984209bdf04640364ded828a37926f5c17f17f114ee01e853a9bd3049c60f4de5806e37926f3c03703fe01e264fc2fb0236327a6f2c1ff00f9108621f84208c370a6c21f861a9a4336bc5c24409804a34821efc3df081119ee267867a99a3334402a4bfb826e05e22adc04117f6334430b433f808a077c0e78c3501090cf619e800f067e378414d855b1bc714dc0f84de18536045407d4c07825e329a2e1c255033d0c4e09a831305b515660e68183033d0fd605080df017d0fc61fa83f1095114d601385d10b9e174c2d785b9184a14d4195443d886e10f42e1434388720a6c1a185330ab214dc07d800d1b290d9e0168c070b6a14dc1b383eb02fe10e46018d95088a093414b84eb05b1377e102807a99a701041b08cd30609328e08d83b106f6328a6eec11700dd376e01383289bb30f2c1a2433180820cc22f4c3290bd20e126ebc3f30895375608c8dd38712338667085ea9b6736cc0374dd197e601a26e7c501089537366d9806c89bb13740f8429d853a06a229dc03f0a75372e15481049b9305541544dc782163262147c28f063909c6138826101d5097612e80509b8b0f341a24dc3807202fc00e81a49b830eec1a2405980b2152a05bc1b900ad02b605b80ad003d36fe1d983448bab091c12285d49b7336e44ad4cb1804e32c468d4dbd865636ee61683449a37009c0284cb7805601aa37bc245049632da30ec13d0a060e522eac13d0626140c16a450f8ab21752255c02b1a350a06255828089eb12b415e824f09ea143c30e461f8056187a211c0390171107620e841f08461bda20ec6b7083a1aca6dcc36112c136de2a3806a9b6b17446b74db398160e1a6bacda7077635d26d8c5d11b4936be1bd85528bf30df408785f89b5b01ac6d5c54b190216c42e88329068a0d4c6d4c3a90729369e01585489b4b0efc1a24da3821601b2067c0cf0192018a6d0c02b1b09367e1b0837897db00bc5f64d9d861e08d26cdc1250201366614d85cd0b0207ba6cbc3290bd20e1a353c50d0d4d365621c81f09b2701041824d91877e0d5c1a28c2d0651363e0898c99805601a22b9c06300ca03242fa41b1803e2f4c0d8827a860f15cc1834421842207ba20dc3231931105620d86b70d6a1054359441b9b1e108420d86f49b1f1be420b86f6989b0dec62645cb8a9632042d88c070b960caa6b4c02900d5353608c8d691add34be275844e983700dc60d45cb808214fc2dd805100a60cc41428d2e8ae3353461143ef838e15c41f7430b824a0c2a2b8c5cb0ae1363601a814100f9362e0938c229b13361c6138d6e9b0f008c6c2c11900d1360e0118d769b030f346bfc60904bb09741a2413b8276149a6bec08b0b2918362bc8c81087201ac002860d020931b62bc8c810872154c036806b01e231b26bdc4c7085d35e6664837b168d347627f8d1c9aef01ac6b9cc811ae635d62e883449ae701042a3854b0b7230940288375060935c618b82389843025c6104d6f878e0d1212ec5450bb1027e04f825c8a6b14d41984be983862fa20c8c53f0a7a15a42dc819108260cc26b6c17f0321340e01185491a0535ae2de85d29ad3309c0344d03808214fc2dd8d029acf010403485470a9616e46128d0293d7309c03548cb86fa154a29ac41717f5039629a80e5119600bc4f58109010e01da6b2c02718d135662d78328998330c402b4b438102308a260c4c11ab127ae29a89eb01ca232c59cc087183d2cb60058052947b002463c463799ca03ea072cb2d1672039451e80270c6d2d060458ad893d714d40728a3d0282049c5a089eb168633045964d639a120e8a6b0c3570665356e2988d5a837f00b40df4c01980206426afc02706ae17e42f4832889bb))) (q (ReplayFast.packedGroup 6 0x2c7c2e38a5d14ee0ecc1b085db01aa180c512802d1bf229c41bd8357065216b42dc85c5065e0e8422b8a808bb70d842ca8a7106f30d5c2c28379000238242ed45c79ca62c7c04385c715f62c641dd85e703ba2a3c0168d911cb5179e0178087008a018406a83610b2a2c441ab83790b0a176c00085e69cb7165458845c79ca62c7c04385c703ba11c4567802d1b2216545ec4e5988e237045ef45c79ca60114043802f00c203542388bdf175e0eec6e083610ba6171c2ca837906ae2f6272bc02d1b2137e60178ca700f205141044b1f9bf22c7c2348b2480eb04fc03a4e558062037c05080ba9ca7393c6b1cd6312c9076e6c889a2839b076c0e6827a9c1f30142d88e0e9ca3083c7144e4f88fa369a1aec35d0951391e09481049c8b0d841d14e418016331a717c253084538b60d281a304aa082a069c0df0142034a69ac14b1a6938ae60285b50a6e38a621c8ccc9c3b327470b4e1b86fa04541a14dfd86fa2fda6fcc47109062f8a537c3bb14dd369e23189669ac711c44da4d35821a3162694c02d04430fac21c85370ada35b41108ccc8b4f0df4694438b82ce169c1c5436398ea049c6c68dfd06c534a60878386968f2d1c6514cf783063272671c301077a058a624c10d05361084649823c8747052c1bf83a297ef04341a14a7b814604a4211485986f60ec46b140fd82ae03f400f484f822e058a424c2ff02c520f6022803317a51fee1228249034d1fce0ea825303411f6614d8a088f97045c08e8a628f8f00ac0898ce106fa044c1c447ab939e0fa4502479d956212245dc4103829a040a078c43f0af2154c0788e328f1701bc2cc83288f0f00ac088829b1c5201ba3bec09104360544042477586fa0dec4454315862a078411c476f81c631fa3b2c1fb1c611d86451846d1149177e1d683c514f5160e53f8a270a6b0fa40bf8c0089e701140188065866a0192245ca1f14e612260bf8d348587010429a425b8146348a12ccc2d1b8102de06a80b6848723cc47c824186f633da11fc0410c2d08f61bf814b01f1088e022808f00622fda10bc245048e0b620f5c24b048e04120c9c761032600ac035854717d6153c2d08537048608fc7158e2f06821fec6d387ab0b461df408880fa8327088c0c984ff03d638b441e41eb805601ac64085d10a9e14dc717884f10b20ee41a241938ec207ac3b28e4703ee00ac035854f0a6e15b471787c70ed2064a0f5c02b00d632042e882410a9e168429b876104460e0412d8259047e08f422081eb1c5e085c2c185df0912187c1a2876f06a60ea427584ff09160b0c084839289171e2c1e789748913122c244823f047a1e54072811705860afc17f84f28edf00ac0358c810ba2187c1a9834507520e423b0c2230ec204f4284802b00d6153c29b8e2f1b5620f23b0c2230a12391c1008243047e00ac035854717d638ac1a0876f01f61dd43b087691c391dbe015806b0446142408487751b561e54085876e8eeb00ac035854b0b6214246248353065a1da61f2844889d30d5c30f422389d21e743c3802b048201ac2a785a10a6e08fc11e87cb19c6168c3ba8769057e088c0f547cb80560904035854f0a6e2fe4424479d89d21e1c10f8e410fb200ac120806b0a9e168429b823f047a07ac3e58223057d1e1e2748e47040200ac03582410a9e14dc2b6823f17f207ac120823d0442063c3e344e989d21e1c015824300d6151c5f5854f0a6e08fc2d187751c4a38bc1a08e1a8f0f391c0fd85a31c8913a63c3802b00d6153c3ce85f909d11e762d085370916096c12c8489047e090411e84410fe61e7408b82c3057e38bc0f582ff042e13cc2ef85828f0f391c0fd87868fbb01bc6fc82be8eeb1dd4671811d0ed11dd63f981110ee91f6608e8d290f151e1e3c387d9023236842a68c091c2a1f72726c0a3025200e412a80c09c970114724c08d13dd391e2268e4387ca106a3e5c24117f21fea3b2c243047e00ac3e58e430eca0444034854f0a8e14dc5f580fb06823892721c0ed1c8539163b28ce30fb138ae11f8241005638aa721c5a30ec9390601587f30fb21e746d38df900d535ee2658d7a81bb04d406e81749c7f2fd41964d29822e04643f94cbf9a5232fa274c02b107a209c3ca8e2f023213a271ec0df18fd38b60158e2c9c770cd45f84e3987a605e26f0c5ed0b9d30060168c008c37045430d433f811a0cfa288c4e50a21359e0118d669bbb009c63c4cd986fa378219ec0110679335e0118ddc98a300b466c461d804a33622acc1f719ad05ae173816a87eb00c41fa452580661562266c08918a1130e1e8861c882f105c26142c7858e1492066c4cd019938de28481fb089d38d612a81a09c6710fc0f84e318a12112a717c43f1c4938b611f8241087e38ae0358bef03e130b6616832a9c53153c713c43f1bc538760158e1c9c4b08fc12081f09c4713fc1cb4e21824a0e5a70fc50918913876035854f0ada064a6c7c5ad18f9338e0898d8f17e6090c11f8ce28ddf0d8426786ee8b8700e42e14193848208f401481929c3703ec3be4e178256308a2c7c5370b1d369e11f823d022e0bec15f4d1b8082346a624c13107312d4e09181009697081403c4b3f827e329a59bc3e9095529161db8361074527be0188c4892eb0be45a548d582a2325217cc2f90ba22cfa2fcc02b1b2113561ec839285f30be44ba8da7166d) (q (ReplayFast.packedGroup 6 0xd4c1ab847703ba38b40be8bf91b2a2ee414b83791a7e1f640724d13819200ac68980c91ce639940ee83e5179600cc015806700d6153c29b8d471c5939d670b89fa90030ec4400437984aa050c1bc8e2c9ce70324737847108fa2f7a738c29b03dd39be1d98c2a9cdb140c1ec4e6b8222042c5204e69879a30aa733ce1d13b509e605082789cbf04dc1ca4103824a040a6e8cd37083506fe0bf81be85d32ae417489ce899b042c6e884cc9b37061400f4d3787d60f9c55a44cd821634da21ec455074110ee21d843c81e3366c26640c98192332c0784e538b5a3592174c4371a3d03c607882e89bdb02941af4de5853610826d4c1330171369e0068cc281e3032466580f09b37005c0a681210201215e2ea88569b170a6c31848c388e2230a69ec20f1c55319e1f48c0097cf35ac66340e181c232540304bcf842215a621f817f1985056e6c8895e81e3056c23e80f113520ecc1a285fd131d03c6078847d10e90c6e0a68d9a81e311f4078422186fa0d0a0edc2e5063503c60788951005a076c0788951005a03244d4808d044217442e785690b5e16e41948353026e1dbc07180bd037209340c78e41131d08866df89a881e30324019808d008a038c72f40c9819203c41108bce8bff10e40bf81f10b3b0a5c69f4445980a16b41918be6844308846338b03145e009c3008af486c70cac2ff84448443319c1b18a69044229a4532859d14c60dec6b28357075616cc6048e15070a04242788de501c93156050801e8b3b16540a0859d168627022f2c5b91c1916765348a651bda039421c832306fe0a6c5358cbd0841150e17e8a6c86c7319c0138e531a7a0d8c5598601154d0e2e2328ab886c70d8c1c58e5901ca0bec01380db0c0217945c843638716396407282fb006a009c0a0859d0a7e150c2ab85af0aca0ca41a9836318aa362a2cec0db0716396407282fb004e01446d38041076e27ec70b8363028e0d4c0b2855f06510e2e72c80e505f6036c2ce8bb306ae0f0c08d84f10715167606d8e5901ca0bec01381411cc214fc2a1859d0b5e1594194835306c6280c086829b02ce36a41604e618c122e4a72cc13f1bc9369e0868da69ca7009c5df8601172d38260a38e168aab043434c85551a6931560a5810d18aa34da2f2c3b11946046c2f24da989d636a26d3c14b00a2057400485610aae34da62acc5502b9088601382211439362e2328a089aff00742114d63886e14c26afc4370aa534f60138c0507d62cb60de85b7180215145964c77821e0df46af4c6791ee22ec23288f8989709042d64c17801636525e7c0f105d3266c625895c844b0ba421441ff80a2014c06a81b91b8503c60648e53044a03c40ff8e611b8a17442d78c0508c62a420ffc22501e2398411280f1179e009c63385d1182e310c2d78ddb06560d4c1f2846316262c6c65181ff15c1319e6e084631635305e0788225179e118c2e885af1bb60d4c2e7832316360d8c4f28be78872347a5e7c46311892c9670485ac946b0dec6ab4417882e06b406c8c1693c7046c35240f1844a0c8c4618a35004e2c941e68d91068a2c442e885d30aae16bc6128ddb18f20d4c005800906c6278c58c80f11a6d2b460a5837f074928561e680271afd274e0868699853608f2112c47d044917f62e885af1bb6174c61285cf0b72364c1b88d1a84f3028c0ab4225844a11c4540422584f21a64112847d0bf91bf601386088bfb1bf46e085fc8dfb174c61286fd0ba216bc6b28abe844b11f434c82791b8a17442d78ddb06a6363410483630bb2159c2e98c25028a121463281bd044a274c5688503072a2b141d4814b18ed1bf60de8c648d3311f413c86991b8a17442d784711aca2f6234cc2791cb237b42e885d90b5e159c6ed835308e22d7c06d83cd05f60d8c0b3810d142917f66b78bce8bef0a6c08686988b8f06ec07e440788e2228a13cc47d04f10de600e80c084f311c448941ff806e07fc09f825504ef030400e81a680870cbc02180fc84e7049c69e415b9b4e358a07ecbe7080e17f42fb40c98192171c3a1827704e609e410e8087008a2ce4042812702ad03262e380c912ba2c1c5848437145e0c8c58180fd076e2bd41b0808315f6362c4ed40fd886e021c0228323010a2bd40a3836110b2165458040c98b8e056c63380c908ca0de455c40c9864603f406440b5816a1bf207ec0870106329c6f38d8b0212399c07240c9810e379c072802f08ee01143018085167203f45e98109064603240aa8e6788ca39765048bc106fe0d0a07ec27504de060c07e447788ee11945e3422184423012717c17f1cb9088611085b49a53039c7174c678b8e056c625c46513392bee1bf8d0907450de66028d290b69056e2e3899b010e29a45cb8379156e00b45df83b706c216545db835706f60ccc194858502b6319c2d64379972e00bc0438a69008a397c06a8bcb177e0edc1b08afb06f22eda064c0c9189539965e5846b17892bee6f68c0701ca312450345c79ca6171c57d8e6388fa39862318a369cbf018c30183349cbb0fac6004df986fe18da57dc47d15f6118c6fc4e5b805a0d841ab85849bf30354043859514de2c6c57e8b1306c20de257dc47d005e021c022806100c606e419a860308c62c6c5488afd180a0fac60085ad001638222f3c2450492069205fc24b048a02fa2edc3c71619171e7298087008a) (ReplayFast.packedGroup 6 0x39820a8c41b07ca10440a880e5028e00ac035854d0aca152c612854f0a6e10e471284c50866087c418828285ef103426280a7156610e4262802b00d6152c612854f0a6e151c191842d1c0a2ac469f8ddd052e305a141c11701b63774632815d007a00fc14182f70a7110ce08b8540885b273c174810b19bd103605380651cca295218ac4c51439029e18a846300ca029c615433f9c8639b218ace69005601ac10f841108c6172c133c06504cd0b7e08881c684cf118c52f41c78536365400680f482a3076473640a7879a228a032c091014e0114133815103ae00cc03241518122099c0158151062e1dcc18a8e7708ea2b2a0a8c091014e05441338473038e10cc42d833f0edd054613380a71c76083c133847302a20c5c16f831584ce024401587731d090b7e133820f00561dcc687832b0b6a14dc23a84ec82a300ac73f832b0b6a14dc0a8845f0819099e053823181223a0a0e3c84308c621720c0c14d020d05467148ad2814f029c0a88181178e23e45e08c0d0b5a16e47434181814e05440c081b9005611d44878cd517550606048818102a2029c2398c15038d06060c0823103e6054404882358676193a118c02b08e6029c0a88439038e083c10f8231178e20fc42080e507ce338c1b18a0909e20c545dc4231805611d4487806b03c3172c5d541c797ca11d45e64181841e05440538473012200ac6878e7b06560c5c2da856d0a6e13b458c84751571054605384730122087c208818102a2076460a81e08303104405384730122087c10c8151031607640f08d5904ce00ac053820f0432086c118821f012211cc0f0831702b20cdc035863b0cde191c2a782df038e14dc0c08d54846305340a7878119c61ffc3fe8c3483c300ac48b806b0b962ec20a8c411014e11cc048821f005639ec18b8e77116a01ac2e58aac814f054404880a708660c5c0f0823103e608d2118c5a308be0c8c2318bbd01ca3a0450241e1867200ac22f844106421c7436c832b08c616b447a8b9503a311642dc833082a30244053815103b208c460a847312ea168c191846317863a0450541518122029c22080670bca0c5c11a8237037207440f0820d066e0544042801b16a638bc2318d5f1155066e68f85ce82a306e42208151093e30d47178e8c82a305440a78c350336123c24d84c707fa10b23ddc11d022228022f2c4731d16301423185ad11f62f0c2f28b9a881b3a3c56640a7814e083c015845f06461dcc2198339081a118c0728835106e1eec18a8bbd094339e45da440d8432103410d81f30d96115c231845f0d9e2e545de851306c212841b286c88f7700ac23180e519c6117c502477388361c762318d368867118c38e40a7814e076410c80910f76356423180e504ce168c107802b0866338c3b944338056083c716821901220c8c61a843319c6280c73c8a0088670c5c1e88bfa84cf099c21947bb83b2083c23980911ab2168c3dd4e798482047466f4e2d99c61dc23ddc9750056118c73c44d38482394a053c20f1d1e029a18ac3d10615029e18a8229043608642398e8b08c61ee43dd88ab09a6029c13d44d38f7610ce269833708650c561078e8f062a029c23188aa814f118c7168d5f1562029c18d43158436086404884630f721eec18a827a9d1f30142bb84889d1b118c3dc4e8b88c62aea276ce29159511ce276847908e53a262d18a0488e711842398bc69d030dfc08883429ce70fac1b144ed9d020764048802b08f211846ac80e509da168c7398a0884630c3c1184e8181223a0c7404e859cee2ae2740c4611d0230142d685b91d0a11e4743cca511f13a1623c8bc09d07078c3b74e8188f22ae26afce8306463a042318e0d139e16ec1bf8d5e9d07118c5594e8188c62a9a73fc3eb07ce2b32687c3eb07ce2b2a3c0c77f0f0209ea38ec45f08c22f2238dc71d0e3609ea04cc0991a1d17762ee857a9aff09546bf4019803a00640604e7d9c2e282273dc4c515a535fe6bf85c29cf3338c5054e73822239ca73bc3eb180a16d42b68537163338a458c8d6c9ce701bc2a785a119c60a6c1078d4f058135661878d589cdb07cc71a4e678a0614b2716c43700560c8c1ab83290b5a38145594df787ca0cb26acc1f3047134c61d68c2a9a2317441a98d588b9700ac2e54ce38536321e08881ef19bd2c660dc8df6960f042c0a58ce28f1700ac1c8839706a604243c54a7b82620e5a3ebc25514f50e2e0958d30841704ac1cc40c98716082c58380c91cde2c62105c20b071603242318e6f1635082e105838b019200ac30f806b0a8e152c2dc8c2515ea00ac23b420b84160e2c54484c501910de60518d3f1c9a366c1528c8684a701bc1f28d1084170e2c45d87d70faa00cc064802b00ce01ac30f841b09a2153c1a9835707ca2c1429b8b0103ba0de4716820b01ca05f40c181a11b2a094c14d8e669a8f05f43c3438b9ce6351c064838b11ee2e5c732c02b187a187c2a3854b1c8b16e461284769a8f03241c58e7308ca23e461e85470b722f04652ce0d173112561bf8bce87eb034c1a6c365092a0d3472a83f5026a095a02cc1bd00b235a223bcd93008232921c5c0c908360324739847707162adc6b4854f0a6e37ac5e54d41876e3912689c3931cda0e623ecc36d1a810e2e739847707d60e2a23bc0c90836032430f80c90056344c035854f0a6e0f940198e7300ce)))) (q (q (ReplayFast.packedGroup 6 0x161450383531c9a0394630838b176d088e015832314d22a0452e8a7707660d842c2835306ae29c41ce838b148215bc4e38df9001a1e1a0e4c1ab039e156419a41ab839e160c022808f010a051c0a8802b00ce0c8c63f80d5035607241068e6917962e5c5df843f076e0d8442c858508e62eda0e4c08f18fe039c022842d1c7a0dac0188bd3010a00ac119823703f60b9c18e81570146007c5fa81868357023c63f80d502a200ac0d58a69144a2a0452e8a7702fe0ecc1b0858506a60d5c538839d14820e2c3c389c68357023c63f80e7008a10b471e836b00622f4c04281cf02a200ac027821f046608dc0fd82e7063a055c051801f030e16dc2a881ab00dd061e195832907ca0d4c2248d7b06a213f427b8c9d030e12a20d5c17d0146145c208810904b604141118449052e0bbc0d581b307ca109c19585290b6a0f5429b8381039238cc51341c99802300c13f81c909ea15d430986070502121c38084570e05160e0f18334896b29bc615422382a612d408241cf808a39240e7406381be018a0e7c1cf011e1c74114864e839f1b647348045011e02141118bf106461c740dc81df039e06bc2c1861501da00c4067836b02ae0bcc37685351436349451046ed94b629d4511837f06c210fc0bf8cc30dda117437846d9811e0114042822317e21b6438e81b903be073c0d78031019e2f4c1b58773156a2ae45538d2515651dce29a8837172a2ef41b0817f193a0edc3f887ab18011c76111842c8db3299c5358a1d14aa299462883610b5a16e468c463b88d22a0230ac6150a6a1e143c18c9d137518563d287a3193a27122ffc50914f5179e0378bef091117965318a65048229aa2e5c499183116ae1ad80a5017503be12a80ee838f071c08c810b1111162e30a832a81df00e40774415882210541f18cac81eb03d407c800d068207c22b7ce6b13da045c4e341d59a4e01ba0e5c1d5039609ea13bc0e5022e29a2077c32b06520f941a98276802703bc009453987d22afa292c32b07ca112a279c009198d13b6225833f867e0e5a259cb5b07310b1e1f28c00836b00c46bd844b0a0e0b1c25982cb085e06d4273835f094e32fa273c0311caa0304125827a89c305fc3c344df8056047467084d189de3132176cd3f1c2e0bb43b284e7089113161078ce2897f07ec6e744b987ca32aa171c2e3046d0cfe08484b885d30f9412c425387e639b2127c49d06bd071e2b7889c82a3054400e80a700ca00ac0e380e504a6045c037854b0b620cac71d8d36838f029c0a884d1098a118c71d8aca82a3029c127803303c60074015815105d2023c022860f01ce039408b806f0a9e152c2a685370b62302419583e50bce0cfc0e38d7b097e028c00f817d0306355464e8cc4897f28046518a02867f029c01582e9003a054402280e5022e01bc2a585b106520d4c2a385b9011e0c8c19f838b1cba071c5018361198e0cbc21c854f0a6e11642d541c7805601bc2a38beb0a9e14dc6718cf1038d0cfe072832317260e2c74089fa85d30544053824f006600740328323008a183c07380e50f2e1e6c6308a6514c63a0417489c082a300ac0a8831580d60b7e64082678ba237120a8c0a7049e0074032802b0646183c06a82df04ce118c6308a7914e60ecc1b08e810b0a05444e442e98146317470e42df803a01942318a42849f029c0f1801d00560c8c1278e6901ca045c03785470a9616c41948c0506a631845598ab107160ba2127c065062a029c047801d0882019c1278c050b6a14dc728820d841a08ca127c06508c6289a0a8c3530715007622080a702a2093c0eb801c82a3093c0a88dd084a7299c22f8a6a82a30544127c0a7049e078c19f424f8056094c25f832b0b6e1544037810b055a093c16f44bf87d60b7e16f8253014e078c0478065005631fc55380d515660edc1b087f10b0a273c1a983570252344c558447386a60e760a18d1285bf094c05381e300561314035841b08c632041f285d11b8239b45634253814e078c0328253006607cc206839d0f360b7a1cec065014e094c0f9808f073a118c23c8a8284a701942628a2708c6287200ec1f300560074736810904a50b861888e66854304a4611424f865616d429b856d1c5610e40bf8d6d06c6300c6ca84ad04fe093c26f82e10b160a82219c311047110b604784f2881b0914124819e873b0c4465d42df8c1e075c04782551c7a039c292827b043608ca141cc271b410786195832907ca0d4c01c81f304aa050c13b40a7814e078414184d111e90a0e26881e1014e00ac035854b184a151c2dc861f08ee2e520f0c0a703c21344231890e83c3029c015806b043e118c26881e082a3118c26884c51595007601c82551cda170c00e8185097e0302053c151014e0b7c473806511360a0c455843903b223cc0158323067e039408b806f0a8e347c2f688871c2e23c216fc14702a2029c032889b050622ac0ec88f3005600e419f80e5022e01bc2a785470a96153429b8beb0b62302416f83291946221c1a988f1014604ac0a980bb09c2030217bc59d110d0a0e0158c050b6a16dc29b855100de042c08c88870bfe23c20a8c0a7081a0544015806b0a9630943048b9882a3103417b80a702a20764191802b00d6151c21b85310a9a15942a58c2508360f941418d1f1c0a16e473680e5085a364c1ce8432885b39d45c842838056) (q (ReplayFast.packedGroup 6 0x2a7c1dd83611b8a196c33f85cf08ba17141d340cb811e011403180310146007c042815502a617d40da81b302fa03440a38077005210fc07380cb0b1e07b2073cb71062a2932065c0cb08b6116411b868708520bbc2918d3f18720d8437f40cb887e0c9452483b706c221645b78d3f052e38cc2bd857d0b7a17cc197845d074d018e0188045011e086410d81b503c617d419a8062816b114c19740ab96ce293c5c18b7d064a0c3204cc0cb06d5020e0bf8e3280ef023c0d5808300ee075c05a80ab0132123c24c849d0eb221542ca8de703ea142c1af884d0ffe0d5c27886d08133026421640ab98361d5204cc077016a011404c81d70356023c05580e71cda306c4b9899d132225044d58187125102d603b8bf1066a01dc0478c1b010606ac0d880b50ea2118c3a141b18e9e118c39f40b580ee011404c81d7035602ac0738e6d016a03944c38937132e24840c4c3b70451061e1e68228816b0c8c0d5804500ee026404184630169039e03b860f01ce037c0eb8bf1008a10940e781b704f502d64c7893f133626a42138926815701dc30780e701be00c4022808f168901de0188083011e061c2ca8093031201dc5138acf155a2b0421c8ac70bda178c6518a9900eb07e403a4077805a01dc0c380930312020c21681b90156343c60285b50ada35b2055c53517c501de0c380930312023c2ca81e318fe38f403b8ab9144e2ab456083c706ae02d4563407783c6020c13f8187041a30142da85370ada0fac016808f03c631fc0738e3d012600c40228077024e02ac0d8808502ae0b9c58c420d811e078c63f80d5030e024c0c4859501062a045e58bd9159e2ebc1e3802d06ae34ec5ef418986a2061c0c4820d0622117c55a435188c60622188c463180a16b4047859506460c44120845f17790c4622f8bb485eb00c4154c04517a50626041820d03122adc2348ac8831308340418187011e16541918189176e2f146288c4b177d0626041820d030e0aa40418189087e023c2ca8083064611a45ea837b0b9a157459c8b3f0212049c5ae869914250aa631d8a7c816b0dac1ea8361016908360f181870106083413fc4cb091e126c26383fd085d083604781e318fe039c71e8031008a01dc05581270362083404241b1843606c2106c08f03c638f40e78156830f06ac0c3808f12a6020c4da8d3d133a11d423c89b11372078c11b83110419061e0c38279811e1dbc022858313dd061e04181ab04f2061c4cd845f1331061e2318279010606ac0c34279810606ac191808f03c631fc06a82791292266c4c38937005a10dc60289970b5a0edc1b08d1f0b0a24841a98357132a04ac105839d04b509e604181ab04f2118c4a84279805a118c04781e318fe035404181ab127e263c1e689a906c216141a9835713460e744b882290716249a114c36102960e8c1bf810d0bde17c42ab85bd09e603da0c4c46917b5061e23489ae82d70f942264083808a020c047827f13dd0406394872704f5033e0168d510911020e067804500622f4c5f681ab011e086410d8083030e31fc14181b5093605ac0c480a3016604020c3c03117a6075c0ef81e304520aa20b5c3230e761cb43a187590e92109c3944161879a0f82067c04500622f4c5f681ab011e021406781e30ab20d4463f8e3d039e08cc11b80d501ce0dac13c815703f60bd40b5801f02c2254c4a089a5133a26ac4c883cd1cb505860be8147064605840c3802d1296251c4a6892d061b10fc1b0885882c30c8c2d985650b6a14dc2d6843f1c6614c414b8105021210cc0b0830d076e265a219c93b06f624e2186ca6f02c1033e022808f010a00c45f681ab085a0cd40dc81d7019e0c344a9853513610c361b581af03ae0cd40d5830d129e251c692894c861b06e40d5832302fe0c346338155134e24f44cc898d124a109e1dd843f07c30d8457d4351808a023c042803117da06ac0f18c7f1c7a073c71b823701aa055c13c838b02d634fc09582ed003e0d4c27f829707ca05f41cb83a9064e16cc1a885c91356367c4c843519c4e16d2196c5b106590c360dc8c670e961d342fa428f88fe26e20e7c045011e086c04282e7046d06ae0d5808f0ede160c0e7427f8b061dba111c2410b9d05ee18b83d102f506d671e8d44835706d40d5821b0432073c0a8808f066a078c71e8c7f01ce088c7348839107609ea111c7a70f5209ea0dac1ab06a206d419a81ce836b078c13f81ab0436083c015808f051e07ec14082391cd20f641868223036a0f9419585b50b6e14dc2a88d850f390a3e0f1827f0356086c10c820f008a023c21380311c7a31fc07383e1047234341474427805612d4072811700de153c2a585370b6231f43ce43e197a609ec24d8d7b0312111c05980ad07310d460eb828284ff073c2c1827e8553113422784bb07f6126c1f08c5504f509fe0d5827f050707dc019840d0c1e086c10c808f085a38f407383f31af609ea13fc27f08590a060fd843284ff06ac10d8219041e073c0158323008a023c0188e3d18fe039c2e5851304fe07ec11c831107b2088c0da83e5084a0cac2da85ad0a6e179424585df0dae1b545e984570f5e09ea13fc21b0432172c0188045055209fc0518083020d09fe5e9827b0f0a1ebc3af84e10f19088e28484ec83930a0c6b741ab839206ac30780d502a200ac1118e69172e2efc1db83610fe2) (ReplayFast.packedGroup 6 0x16e42a2823f18762ed40dc825283c30954013832b065203bc1f28353021207fc6418c9882d3009c0f0822902a205a44cc81d91cda0f941ee832a8453165c4cd41e1932a029c5db41a9804e07842db85450df9015650a8055011600d45a481930116165407280e703522ada109c1c11561064e0458c1a80ab015450a804101ca084c0c94055942a0152106c29b04cd015602080e500aa0834109c1171932152c6128ddc841b2524073809e80ab09e40728213004e0834635822900c6266c19b80db00aa07646eb83f3086a1fcc26c4055804e01044cc823f0b7617042d78545065601541f281b903420a2c20a420d81ca018c095820d022e0cdc347427982a20836013820c84272854109426786fe339411e421381ca099c013827903ee0704109894884f3009c109899a84cf28540a8802700820c94072826712422fdc1bf899684ef0cac19883e508023222133c99707160d4c5928328836706cc54e425b80c607044554243865a152a119c0231b0108ae035854b0ec216c427f87690655085627f844a842734ac66b420d8c02265a0f1c3611c1a14342df85f30741070607380c7011635f401a807501ca2d240d4c325176e10fc6f481a9140d031e0d980e70382078c0638193932a064c72941a986fa0a6c2e685810105064e4ca83250482265a063c20d018e00b419285e51b6d031e2cb8193105601040168325087e05fc30f806b0a9e151c2a585370b7214c41a78c250b621e7404183311b260d2406380510656085410984e3080a03641f681a8841b29a42cb8bb683c7018c436889b11e204640b08547064a090a0e0c1b301ce078c04f8e37008200b44cd8165864a01ac21f817f0a9e151c29b834f0a62020c07982971a7e281a04fc02d01ca083404f893709c2270469f812b052e096c6098082813f0394016822b013e266406d8164813f039411587410e7a0104016832500c610fc0bf82330656033c60085b50b5a085410981c10a6e16e41a785310106364c079834b018e027a119c22b008200b41f282ed12420a6c041857b184a16f4198840101b608c619b8055037210c2115c02d022e08a66958c98841b00b4192899b04ee05842a3854b1c8a18420f1c1b301ce018c44d88f710da078c71b80e483c7018c08b81610a9e14dc27082f70105077e04581d783fa00d403c41b39492018c46c80250c022dc20c3c0250365039e0c380e7064a28740a88949011600d42ca807515620394278811b01562aca0dac29b0105039e0c380e707d600b421b8063180a16d42d685370b7206d404580350b2a01d4072836309e223c43ce81d188b20cc20dac063180a16dc2a281510dfa21b20d9c1c30ab5061e0c38a48835735747064187864a018c54e88d9030e25e404580350b2a01d45b780e5023613c40558b70830f00940474169981a336c11f41658082070c668861681cf018c44d8a1d180a16b40e88e2a815709042f18800811f33e43044063811e018c0c3408f84f2023c03180ab03ae01dc0ef8b8c811f039c1928063015601dc0478a5302ca306c4c1416580c601dc1338c8118da01b40da89f881cf018c03b8b7680c7018c05581d700ee023c073881503ee0a0c11940e780c601dc231880880c709e403140cb88d224f2031c077015600cc0eb80cb00c610340fa873480c7032c0558033008a023c0318085183606ac0b480e68197032c05581d7006601dc0b2840d03ee118c40941658366059405581d700ee10b42ac8b8482cb02ac0eb807702ca29440efc5590859059606580ab0c1e03540eb8045011e0eec6e085d90ace018c04281471a9e05920dac109014618320d9c463019505560008cc68197032c03b8b608197032c03b8b70819701dc5248077076e0d8405587f113e2201c0eb8033008a023c065808502aa06d40b4c0a318b9032e03b880700c502ae03b80ab103202ac03b80cb101208c42348810819702ac03b849b091e1e44065873717da0ff403b880917da20540b48475102105a60f18d7a819702ac03b880f015601dc40480cb0f6902ae03b80ab102e05a4055818780ee2daa0b4c325015601dc0478aa5006205a45c38a53030e260c2ca8bed00ea2e045c68b3506f610e45a3418780ee294c5c38b77019700a44f58dc081570bd403b80cb17da02ac0c341b186fa0cf45fb418796d2118c5b041538c36173a055c0cb17da023c2ca816900ee01146dd8063030e054c042814708d206c405540cb82d2032c03b897702d2032c0d941cf822205820dbc37f0296042c2668069001e151c2e28d1f08aa0e920d9c16900ee291c54d802900ee0c545b0416980620114047877d0ede08ac2fa81df02d20fd20b0c02900dd032e03b80cb126605840d5c07712f2061c23481b112fd058603b808f008a25f405189790062018c1b08085028e007c0be843f064a21640b0897b0b3a38ca0b0c3bb0af615f42de85f3065e115c1d3415396e22dd421b815281cf023c6a540cb806201140478063010a032c2088403085a0cd40d785730db60bcc22d86fa81970c9403b80cb087e061c0738a19153a2a7c0b089cc81cf01dc01480e700ee054c0d581b183c6073a0d5c315149d061e047804500c60214018857302ae0cd40f18e3c82a70c9452489f1076e0f82065c08f008a018c04280d1028e00c403b80a302aa054c00f85f5036a06cc0658a19153a))) (q (ReplayFast.packedGroup 6 0x17c6c4823284a7022c01a80750fd508ce0d1822b8e7201543aa4157848e34fa02fc05b00be068c3a2405f80c61c641dd80231851016e3e9805b00be1c3c1ea84a704da0da43e987df0f1209a41238d3f0ece055c0a583610d56017431e405f8fbe016c1d48789048e017c3ed8d3f0ece052c1bf8cd280bf013c3ef805f0f1209145f48d890ba21cc4621855704661f3408d880101d20adc1a9823d18ea1d9a110c497094e0d7a098c13103d5017e17a870f0f12017c3ef84a704da09141b480db0d160d843e9405f84be09b4075405d80ba017c5e9405b8f12016c110822b079a09a412f83190e621e2412982c90ca1094e31c810b03d61d9a115c78904421cc402d822b0f9a094c12d87db078e046431c827f0d060b3c32842838072069a13fc2450cca09f4123866b04fe147c16e427f895a163212dc78900b608ac3e68247048a0f3412d84eb02860b5212dc6830a0614243f384790fc5094e1e6867084571e24110805b048e0914156822b0cce198433882b7079e0f1c32686750fce37d43ed422b8f12016c1e68247048a19ac15786648443016c3c4824704421f342ca87db078e307c0938c910ecd08a612382450c6218bc15786328443016c09f8c1e80b7088402d822b045108ce12f826d048a092c09f8231806a03ac05c422b892e129c09f835f0ded08a602d87db0f121cc40e487ce80b708843c4826b04d2097c24f824500b61cc404d87cf064603242ff8767021618441a9814309cd016e110814504be09241368245049600d405c801f00b603aa110c789079a1f34134825f0632091c12282290dbe1b8c15a86a104421b12114c249048e091412582290dba0ae434e86bf00e6026c0188045003d08a612282af05621aec34b822180e60bd404d41d58e1e11c439141c1805601bc3c38547001a06ce5f58cd8817702ec14480c0830707cc2848dd6813f118c00e8063013d031e2a38da0814f028c1528e46813f261c0538b60803b018c02a801d011600d45a4809f0196226a04fc01d006a022c5a480750b2a015404f8a51148229c46f489c70c36394a04fc463003a00d40458b4900ea165402a83250306298c0728a69168204240938221138100760318055013e218444d80c700c6007444b40cb88c6228200ec063003a228471b8063113a0074450846d114a12fc1f28c2b0c3e0e0c25540c780aa018c04f80c71142218444d8325112e032c430802b112a227473c889e819700ac031822a818f018c02a809f08c6226a04fc055013e031c6c180ca818f015404f8d83018e24e449983251aca16b4120893a818f031c04f80550366360c71b893e8367031c04f805500c6360c0208931127e24cc2ac8027125a06cc48c829b010615ec61285b10b7a376c19583311b260f942008371046106ce69f838b052e0d4c04185771bb5031e231809f80aa018c49b8a4902a229a40c1803903ee027c5338339035e100c365409f83060154524893702a229a404f8229018d060e02a81c11439031e02a8a63004603943e581d4813f0154524893702a229a471b8559013e287202ac0c700aa060c01a808b169201d42ca832500c6118c4688901023600d40458b4900c610fc2ca890100ea23440d1888d06fa0a6c2e686370b02003471941a3811637a20c1c0c7006a022c5a480750b2a0154192806304b623c407288f7168237f40938886818f060c063805500c6068c13f828b039211a447f41a380c6060c19c805510da096c46c88f5007206ca0c1c0c700aa018c1198183034621a445488db005235320d1c055018e08cc0d181c900c630ac1dd88fc83470154063823300c621bc0c18e5710c5060e031818310d2236c0c2c119195235ba0c1c1d90072018c0c281c902a2060c480418580c615642318874830707dc1f981a3030a060a119c06310da23c412d88d902a2076447b825318c20392063c0630466031c02a827f05060a2e23488de850730ac1dd8469120d09fe031826788d221ca119c06300aa031c119826704f609fc71b88c884ff30ac1dd8e37119d09ee08b82df00d9099e0318055018e099c13cc46d10f1099e02a8063018e08cc434855910c608fe01683cd19de0f946de41838306103c644423388c6018c43a8e6911c1031e02a806310da096c46c8039018e0ce447a81b382a2100c47b81f70d9606be0d783df07c6068a063c03900c607640a888f71c6e07dc1f980e505da068c6a3888680ab031c01a808b1692165402a83250366118c5bf8d6f087e34842e841b3818e00d40458b4900ea165402a832516de03945ba81b31bfa2d0409389f083c3118c4d740c7818e01540f0823303fd078602a80c703c208cc11f897b1ade173c192824112f908fe11f8945004a182429f853d0af207462dc81d1091108fe0fb8dd709fe084e236898483ff11a44bf41e1846606a62318980818f01544bc808f8046023a028c02304aa00e40208ca100a206e406a85fb0b85015602a80c702d3022c0b2c03500e9031e50a80c681cf16ec0e840c780aa05a406380e70b2e084a073c05502d2031c01380e703f614245fa8524818f031c4a440e7804e010403180e7014e059455b40e781ce266a0b4c43f00c606a40b4822903e601040ff823f1b0e16640f0423f804e0c944cc823f0b7616bc2a980ef06fa04a4490422983b2094a0ffc1f3008226540f085ad0b6e) (q (ReplayFast.packedGroup 6 0x1cbc393819f03e6094a118c1fb0461094e0bf83e5048e1ccc14d8c030c9618c422382bd0cd9067e0f48007033e04dc3a2419f800e024409081e90e4e001c09a8247048a1ccc14d864b0cbe111c33682bb09de199c18b875a824302fc003819f0242149a0cfc00703d61cbc72b8744820311340f980bf03fa1cbc0bf875500c61c1c080820f091215ec2d8846d033e1d6a080c755087e0c8c00384a304d2129c136873906d2144c3a382530202341c073410184d609a412f826d048e0dec1bf874502060402129ccc30cb60e6c32e41f38122001a0f4c007034f04cc293419f99de35943a240bf800e091470080710e9611a43aa407183ee07641f981a080b301740f98059034e11c424180bf033e0fcc3aa8249048a01c20cfc26b04be07a40cf874a817f069c241848500ba07cc02c826b04d2097c13680bf0e4a1c6c1f9861f06ae33bc38c40bf83e601647218c3d0c3e152c1a98c25016f00e413e80b7017d075630f802b187a152c2d8832b095e30942a385b90551069e02e81f303a901c660e82030bc201c40d341d58e1e094c3f2405980b20752129c027000e11b46c887e70fb613fc1e887df004e36443ed800707660d146888e5e80b3097c13581e7094a125c253826d066e0da402c83fb09b610743f087c1104606f42fe86b10d6e0dcc1a2405984be09ac0f3800700b2094c39887d3059e0a7c68d425380b2097c13581e7000e094c1678bff1a361cbc14fc0d5053d0b3e013853f0a7a16bc2dc832b09720cc2129c25f04d6079c12987390112191a02cc4a704da0da4013825f04d6079c035861f0a8e152c2dc85b106560f94218840106621edc12987d300b20dc4358429f848a092c01a8da884fb092412280390349067e1248245006e080c0cf423b8272377a0f9c03103e507ae09281ea8453038c05f41f3800e125c25382450496038c05c80bf026e0d7a02ec81300ba1c7c0c6c06301910176167874f10260324003809100ba042464c854b184a151c2dc83230c22009c23b882480bb001c123824b031a01743bd418d859e1d3c0038247031a1f140f987f90222362a0f9c247048a0c3c0f982d0831b204c167874f043e009c382800702b201ac2a58c250b620cac11487f9061e0634089884710ae11b4429418d8476091c122862f0c6218cc0c6829f04fa014c181853b0b4908a612281110c5e08a4316818d045a18aa167c007048e0b3c3f1809701e21dec09982330ff20a6c3188595022a211a119c247048a07e411942cf854a204a12dc6690cc60abc337425384a61f4a119c30f05a108c612382450a1204f416c40ff8a02081a02ec14d01fd001e003821f00ba0324118881280ff0804169405d80ba0b3c098800708e201fc119877f021601b464085d104b50b3e003847100fe212c2fc881680ff01fc00384710ea90ad616f8d68856300ac255806b021236aa144c3570b4d096e6e0885080bb0a2402e823300fe1ce408b806d190217446e0882080bb001c03f821f00ba081c41e800704660a2417d807f043e0174103818b04d2097c18c8247048a026c12d86610cce111c33984b1056a001c238807f0eaa01b42a3854b0b723094003848308e2110410f81d5055332842e38330851301fc11982890e65017603f805d0e66017411982899cd21faa02ec00700fe08cc10f826904be0c6417d864d01360174360427f84020fcc64242338f1e01fc3958e6f0f4106c6123811d02221e7c69f875c80ff01fc01782a880ff001c0d882b1040a01fc23e871e80ff001c14481b1056208141198289000e06c4158820500fe097c135821f03ce06f4152878f04be09b4075827e856306c403f825f04d6001c10f828903ce129424b824505621c3431f8649031a194c16783fc856306c403f825f04d6001c10f828903ce0ac411982cf806a2d2a158c1bd0c7d08ce23e87c48363001c0d884710ff906c6003828900fe08cc12f826b043e079c123824503620bec3c181bd0c820abc32141b1800e0a2403f8233043e09a412f831904d6079c12382450cc2199c32282b5053606f40d882288467087c134825f063209ac0f384a5092e0914385870d0e220bec326823304b619cc22383fc80ff0924125803500fe007a152c21f01910a26144820305490a2601b8249000e087c135825f048a069c0cf81e907e60a22152c007043e0a26064847d102509fe06d862684b7091c12286610cce0adc33a42538e2a06f43db42338c8a0634330423188fa001a0abc1f5006e055a115c1f91b19025611580950b2908ae12f826d048a092c0a082308013050c00441b1824e1d8a0abc1d90819016e1ba8344800f016c0038793003a1eb203ac34500bf35ac70640098a12085a003c00700b6214402a8820800f016c00380750012022c2ca884b00aa207a004c3bb02ae017c1bf814b0776002466987388013008c266810b001231ea0abc72718561daa03ac06306f601d40ab837b00ea018c0d8814b04561c1c11985ef148908ce64082528457362411541b18e4e362438441578e2a362439c4075811600d45a4807502ae1db441281b10fd9055e135826904be09b4192805510a61ff45fb878080bf018c39180550e29001e02d815700be2fa42e88c8100c608cc003871f04a6077c38342539b421c4a003cc4319020dec0318ca31aae0c8c003825300d61c1a119c05b02ae) (ReplayFast.packedGroup 6 0xe9e1bd83ad1ba50e763ea8059088203243e7439b84620af21cac09700ed0e4e108865881e703cc6ca437194660dc45184385805638fa184c47d15d10b9e23e8a8a85cb0b9c1728372839b0c240e6437581922bba1b9c04501090dc61d883ad145d0dbe444886f022223321b4ca0d03a90d8e00e889886bf250400e893486b331ac072421984320d6420c86f486b31acc10cc413083e1ad2026c04d043202121a6c30515e2118c573430588fa11945bb42bd95aa0c1415e8359062228a215ec0e5057a07741a68ade857b2b5406482bd06be0cd4215820708990af6022835914520af44f7435f86b2024c514435995aa0d6456d82bd06be16544ab435f80560c54072435981ca2b541ac85f912ad0d6656a80c9057a307472b8a84857b2b5415e8957010e0c1215ec2bd15aa0c161828ad6857b0af40724355877230aa15ec08d15aa0af4514435189fe0f62182c0e5060a0d141d981d4860b17f445b4079805e021c03c42e38872378a157c323048109d6045827501ca118c469427583ae068a137c3d109fe0e52134c6e1055e1ba2131c02d1ce509861ff82eb05c508c609f823083cf09bc13081e6841b04842f5407580ea2c720e9c551030101d603a8afe836f0eec01581b681bf10fc106407580ea174458580df12d237046658a3880eb037c4b48ccb1472074c0438b0b118e0eec03a41d381be25a46658a390aae307c09f812712ea274c4f340df81be2c2a070c0230c01037e03387e70fd2098c16f88c7006201140718e4b062202345948469164610ac30181e503a62bcc06f8c350192011c04280e1089a0b94134820684c70ecc1b08a3907b21fc41a289e70ba2173c0518c810b720c140008d8500d22c54084811712ea17fc3068b2684bb010412e40eb84c609d4075434d88d22b821a5c02517f90d261f5822880ab056402a432d864a347a119c3251a0d04e609c82328363028c2b840d3822e06c2023c04701a50c46046876e861b07dc6eb4303800e1e5a17cc05910710bde1e18dcc8093028c2b8804885eb16a464c41a381ca068c59942f3804635cc30542bd9aea07520d1c1d5034639bc4b841a3857a29040648097034616b417941a396be10fc0d189ed0646347c0ea42f3831a23446b282f2857b063446881a313da0af42ca8c77169d068e0d180c885e716545a742a9812e0aa216fc04104bf0ecc12f42dd876a0dfc0f142d9864a358a0eacb5903aa38640318adc85a7063414fc0871839075659880e5167a075414f896f011228fc50a88ce85a3080c6c6429f919e008c03580e5119e008c14f8b570a9616c41688b4d16620cac1f28b5908da33bc4ba42d18a9616c44678d6516610b3e09985e0857b022c064429f857a25bc0ea80e501160a7a15fcbf9000a182215ec0e508fa2b740a88b30855304cc56c429f88fa2b72141c1510191075614181d5119e0a7c4b78add01ca008c03585470b72153c29b8b5908d22d541548489087e2a540f681f707e6076465a42a988b20cc459e429f83aa2b740eb828381ca2d5c2318b5883ab03940ea847d16ad075614188cf1662039459e829f152a30744b78471053e11040ea429f81ca009c5ff853f0a7a30942d785b90ba60ca46c9836d06890a0e24180e484fb0c044ba426d88061be2135c6c70d9a0dbc364426981c604d40ba4161823a0582121c02b048601ba114c2291569094e095839284532a841298abd15860dec1d983231b2236941ab802b004e17444a788b1188616bc6d7809319920e141938a230452110c564425395860ecc1a285cf0b72094c6638aaa84a72a841918ac304a627441bf83b3068a17442a985af0f7e1f0c000832906560d641aa843b1595097e5f3834484a7094c4588ac3076601d4555425395860ecc129894f18562a82129c087180d093e0088bf88493024400e4231840a1862114c11b0452081454b422982121862110c1210b9907ce3108530804300846c841ef853607bc2cd82be81bf0d341b54049814634a40f982210066012411480df0fdd08a605184910fae372a0f9c48f049d07a601c8c9a833f00b4596832a8303044c03441218aba160463740b7800e201a03bc0350b2a04cc0f4405d848e092c0c0405980b2001c02e8ccb0e69017602c805d000e01dc09080b7033e1c4a0f4c497094e0914125835f0181067e0358d73100902de00382450496038c05b813708450486122824b0006008c38980e30846042409a8137023e01b43f5880b0ed606cc2a340bf800a2fe203bc0bf00ee1f3a05fc471102d02de0038497094e00c41af822880ef1ecc014806b0a9e14dc003817f00ee202c0f582310ed61fac14d8e33102d01de014806b190217445f4880c80b3017402c80bf09d2017402c8121033e02fc0038247048a092c03b8071016e07a43de884b09c206043bb41e9800e187c61583530752315a05bc7f519de0be423687fc80ef01dc02e80590242067c05f8249048a07a405b87f7091a1ec40fb8282816f01dc02e8059024207a405b884508d2212a05bc0bf000e091c0f580b70ef2024414d83390cd102de015806b08d2152c2d88c51184a187c3e48353016d07a6135826904be09b438d84690e4501de03b8058833f001c09a81008243017402c83e5083602fa080c247048a048205fc007048e0914080819f017e048618781fb05a102fe05f812103d2))))) (q (q (q (ReplayFast.packedGroup 6 0x116c23883711466088c1a2407180e2294c72b8a72825b016c0438407112503ce21f837d0536034e090841280e3289c60e8a8080b7034c22c8071030600941228041126630141f5805a81a7060c038802501a61164020832508aa294c13180f31486055c0fc812d06cd060e069818300e20094186435f804a35da186c4591aee0d7a0c1c48708b2034c03880250306122c0ef80d283070074539407188b211740388183149e340c499418380e21174069845903060c340a88d0314f90c3649f84751279060e038845d01a6116400e818314fe250423f82c315060d141d4834e830729fc53982c317d229e2038c45d091211640388d77126501c60698459003a117403880d3091211640c181511281060e6bb893e80e3123422e848901a61164239801d07e6034c186818300e2093427584891282290c6fd82ed02ad11ce00e8472891b034c22a8a2688bb1174243cd7d01a509de013804f0ba2173c2d785b904ed11ce6c88a7288bb034c0c98472848b35cc6b440d381a609140648a2a848b11f412280d388b2034c16f8a3280b732c42d685b10b72174c02d8d9281a7117422c80d3069614fc2d7802508e2121422f832b07ca33bc541445d81a611745158487125e008c51b840388da100c03a448785a2285a22ec0d308ba1224230c48508e2121c4a08a830807100c1a7445d81a611c42428a8309fe289c1018dd708c10ff60bf843909ba38a2069c3fd08ba034c7098a2a81a71174246802701a5123623e848b9b22294222eca7108fa28c21fec459088211741fe8da5091217446408c3d1b2224ca1fec041149624e45188cb71a062b8c680854719f60ff430f44898046009c49940fd837603f2243c47114a5118651b848314fd117622f846108ba00946c84473943e384c50c446188ba118400180271432294c51585e10462049c51d8df102ad118622f8d9108b9117e529847114551176539845b88e228c222cc45908aa297a22cca5f08e228b222ac4550116116222ac35f003a30f464085d108b611546d28a5688b730f42a585b108b5115600e845508da33bc530445b80460f941958a4688b3007423181d714b911562318a5c86c7018c1b188a288a70234301411f823e380a223c08d06e50b3616684bc869f13fc3c540f3887205fc60285b50b5a14dc29880f3069d110e28b83d8887b04ac5a185948877387c1c5443388fa2562218cbe9085f0abc2e7442d86be267402a898687db0fcc1f64429991e0392213c4410191109614d89da884727740c48b0c883f131c264852a883311c420ac0c9069a2bba209c3251a8509d60318274816f00ac1954007800e02da185c02b181d0a0e2208282838304440e0409f82b2027a0f5c1eb0615103e207847908c22dda207cb7508da2e32206c0e5053627c2201c3a9185102de00480b687fb12bc0dd85b901f90fee23e895e87ef02f46f680b887eb046c26842e385c617421f1c37b07c50e9623f807486330c8c2e642c5845207dc5e2428d9a120e920b6c16d189d08b6146822d06310a1e14382c506310fb627b844886930f9c1a441c7838e221a1f1c3af06ae17a21cac54f1ad10c4e280825504020c4a0f4c2011c61071e08481e902ae071c08b888111060e54284802b1b590f86238887e872b0a0c44641e9872a222408e888107be07a4100887d005235a42a585b118d2220a0f4c3951112047444083df03d2390c44143dd88d2223a0f4c3dd0895006612a801903d10f7628083dc87bf2234231888e872b0e540848d1d07bb2244236888e872b22341ca887f00ca220a1cac47d11190d6e2368074829f053c46a430380ca068a0f4c20103d10be60f38c8c8477022411d42e3988634bc1c442d583fa01f2125c0251b01091e0458b48848b032452840a5814a00e40a1825506b6030207ec47101fa0cc20abc9c902ae26f423889c0842f17442bc8dea83eb153c29b8dea82af27040ab89c708c627220abc15703be24620f1c1fd1b19055e4df89c11cde270a067c3e5019d04fe19184d2817f02fc03541398056044c1be8d96820b008c080c3bf1851034e23e8a50816b13942274095828a14241cb4077828a377a02ec36106820ecc02e85f3087901761b085bf016901661da81e28013001c0048813100e016402e87eb0baa025202ec39d000e0f7c02c805d0e6a024409b81eb0ed6044419b863480bb0e541ce4059873a0244003880710160efc004881307be1c4c123824500ba01dc3b5873506fa044c0118dd309d613c406987eb062e0162069c007100e0024409809588f2206a02cc13505a90026003844100b2201a003c00700b20be41ce800903be1cfa004c00700b20be41ce809501ca07ec0698c5f001220a2069c1fb0212040410b83030a1204644144095800e016404a80d3022201743b84095800e01641ef8717004e01bc2a3854b0b7230942d88605000e01641ef8717004e11dc40e403783fa1132003c39d000e0b8c003815701ca04e422084a5092e00dc1fe87b907d604143b8839d03f20c0c04a813f1052043c3494105848e092c096810482730e7409c83dc82af001c22083e1006e098c3dc4037873a129424b803703ea055c1fb87fa87c3001c1ce82e382a21cfa003c39d000e01942318755073a0e54003426382fe0fac21c8c0504c6300c2da82b705c50f7e031839c87bb0e7440380650e7d) (q (ReplayFast.packedGroup 6 0x85a1a8c05b064a35bc2e7837306a209042094259804e0962209ca1517050dce19283f104822e121a8c05b1ade174462183c7040617841f9810906a2104c1b988008827285409389f480bf017c20b8c1d0826021c487441781ae2e32209c3c7183a17841f980871ade17440938351111d017e209805f1add104e50a8b8686830d04220805b08c6062c5e88b8107760b4c06483451206087c2e885cf082e174a1a0c43300b6114400e8341183a021c2094451803a0d042f0845f0462049c22e845088bf2854574445d879a28545bd8555165d0d061a08b7e88a328544f9443380b62f6460e8087120628545c044178b5e16e4612841687c3269400e8402871311f4578437389d6375a14fcb89053e237a0a2c14511c50d4662185e102120df41c484eb08a10d0622f80c884a71784084834108a213ac1c4843f1205085e192841311960f84447420b843e105a002c05b00a600142318983088237142e885af180a0fc44a9400580a610cc02d800500a60dcc01683fb079a37142e885cf0b5e1714194835304a6007410b8db912c20e8c105891a842f016c10b8dc484a726ac6a089290417082c1a8825288670ff44c1801d12b10ff6238898287f70fc44da437392a600741b9434b891a22a213bc5570af203d2125cd7d0191082614d866880a70014029846300b60824552824b18b61654045847d1189082623184411c1e121c22e405380a600120a2c4711171014e029834b04ee035c0a2806308e505166c68b8d0412051459c88c287e30074064434b80a62b3c00e8471151d035e0c680d6847f00745c640d788e60322029c05301ae363411f827718b6238c10281fd00b610f445c88c91106312446e423f847e016a173c3e519dd09f61dd8554845b00b440140d798b6035a06cc27d00ea0bfc15e40d781ae08b406c88e2845b00b402d8dc50ba216bc19483530282135206cc46d11c9035e02d8a151b1a07f4012860101ae11c457540d7971e1214578405380a636340fe8c5b116a11c4453405380a636340fe834a80a7285402d402185ca08b2002c0050042014c1738063031a10ca029c05b07e20b9c0028021078e0fec10f801d10ee1d4c4a98757008235bc01285d10b9e174c12e85790b72309406c80d70662014c0d683fc87f711f4432824b12850fc617380050042016c1f8886f00c60fea1f8c24b12950b9e002802100b62544173898087d711c44b242e7831a00b46c088748043118402d82e7004211f424783eb00c6118c57843eb87d60fc2247c18d091b018c5434487831a2a92230c2e7004211842438e5700c62bba243c471031a2e32230c18d15450b9e1738020869311f458742e780b60d2417383491c1e018c18442e780c60b9a1a4c18d16fd09de125805a84e70d2419083390cf1008602d8277004211841398486891713c4620427384e622a2244c47d117109ce02d8db50af20c940bf84391b2a232c14b82731105121e02d802104ee2384230c24b08c2121c00e8aa4890f35bc2e785b91c1a11f45464461849635bc2e785b91c1a2b1213bc05b08c209dc125801d120509de02d824b04ee22f2230cabf05ce0074560402180b600840648e5708c111ce00e8912882f0104013825d0662014c20b832a88c3007422eca151169008602d845d0042371222fc01d17b100862e885af142a008213bc47d120100866028900800b0014031800504ee008402d845f003a21da22fc24b003a254a010c05b00420074471824b15490086045802116910fc66b7802d185909de00281df003a26920b3c9b108e2258a002c00502ce09dc4c1839b88e2256213bc05b04ee35bc1a583f115e20e6c0a98dbb13ad0fc61188d6f0ba215e46f58b35010e329c0938b87031227e21a5c459150d09de02d834b04ee092c45c434b950e09de02d834b1add059e5c0847115d100160028229005a36445eb8471161d0016002816704620fc20b3c2310805001613b805b02ce00141f8ce5712a60dce2388942800b35bc2e88c43000a395c15e811b1c2a2a32002ce571ade174462183c71b220d5c00285a71ade17442bc80871bd22fe44ea416780b6100c0b38b1315160af41e683450ba215e40438de9036a27720b3c3f11b8a17442ec85670bae16242bc83cd010e329c084845f05f631640b3814701aa0dcc6458c7e88bf37ac5a8427780b6117c13b8e57142a229a13bc05b08be35bc13b8e5708e222d213bc5d3184a01040138d0504ed09f617d827c88bf117422f8a151179117e6e285d10ba615e46128bff1bd6240a22eca151159116e2388864869711642e98c250ba215e41a5445988e22a921a5c34b1bd6238a22ac11b021e2202209c90308e222f2201c95f08e226921f8cac108e22a2a1b1c3b3185107d60fa8d6885631da415842458402375a054c0a907e1016e02d8245112e018c22f430d9b6201b2122c071061a091402d8362848b0324122802b08c228dc1b3c02b080509161b38471048a28c21b3c4e914e50c361868366880f3794210859d02ad0d9e038892f00e211c44a0432786ae0c9a186c07100b6018c43040818102385a122c4e9125d04860908318844713fc03a41f9887e08446f8837d067a369a038c05b06c6398c0384183867a386a096c357077e365a038c12d0b2a04b40388a2d14be29745238a57183a0c8c50d8bcf06f62962038c32500e2) (ReplayFast.packedGroup 6 0x8562418004842700146818005042611a40148d1500c6238a109c00508d2120c68b8af082030eb4614400580a6040400282191299070e231834a800b070c0808213000a009402982df0691001610981c3008204040298279038604040028053042a08642fe8dd9064d086616f81c2842b070c23181010082014c12f89a88427070c080800500a60c9410982df134226ac21f8da50ba2232c2d1892284270a1408080531306040400282190386014c027821500a6084a10ac09109fe0c5c10a83d1083e14b40fd81eb05de25ac48e8209866e0822142c10100a60a144c0434b88da26da142c46303860104080805304f3097c4d541c38202001410c827900a60a1443a805310e221dc0e1819110dd070e04881c2850b014c142427980c608620e1c05310ee21c41b083b3038609e2142c46310ed06b62a3854b0b7230942d883311942346c30280b7035a0a141ed84af07dd040608082c3043204040318337012232dc2a58c810b621744302834506da0ddc33b80990c51005e00b8d2285c7018c45741018202086410f8d8306950ad60fd8d9c82030ad410c835f0052018c08042b585c60ad402d43cb88da2f721c8c3cb122d0b8e10c82e31b060e4210ac31709fe0f4410a8d71081614ba1c8c06311c611b411688e485c708641af82e283370c941d9805d03360d12171c06304a7238423188e28433086412982e300a6250c016800502b6014c064896706c711b4116807485c70b8c129821900560dcc2fc836316190dce15884ff064301d41e58c2a84a7014c129832108e2254a190c4710432094c00282e3090a0c821a4cd9113410c9e11689ac864300b402982d5045a26e2171c0c904310b566c889a481fb32dc2a58c250a8e16e430f841b095e11f407e8ca0858739a402d4253843211c4129827284fb30ac5eb83ad17b909ce30f83571cde2f42129c47104321214064821918560ea41a7823f9cde2f82117c3cd00b5086610c8aeb00a62564543802906c50866238821908b200a41b18b86845b04dc68e421980a60ff20e1c3d109fe19f470383908323017420b41018202236a099c11d09a101c617d8c4680a701c40a0806700a60644116822f0266070c0c8821915d508be16f81c280a701c42ca808b0386064410c813300a62bba10cc041009e014c0388d8d0282165403380c9004e2d04117800508220ce4190821908020cc42dd85c10b5e15142c541c380e2316c0e18191026608fc038814100ce08b445c423f80a601c40a08067019208b65a08475000904ce038843d08fa04cc029819100b608b472c81a313ee09f45c241c380e2014c0998c5b11c104ce038824b00a701c40a0803505aa17840e1823f150e01c402981c3047e0b0c139813304a50b0e0a0803505aa2bb2139cc5b00e1094e0a0803505aa22e211fc07102821784116c0670322120c00241c380e205042f0803505aa019c0c8805b000a070c16184831b8208b454641c380e205042f080670322001402d803505aa120c1168c5b114d0646667807080a701c40a080350bc2019c2088c3f00a5054e24288e481af121448b407180e2035c1a48153006a022c5a4847516fd054e031832503be054c154808b168200740b28127082608fa0a9c1df08ea23845518133808215fc0e1802502a5035e06b832704e5035e03883490266120c06b85e10406332c084812700b6275c1e38d6f06fa0b8a099c34900e2094c1a480710265054e0bf8190826708c41b98133024e016c6b78483057a275c0a98af086e72ce460f808900b635bc2e98c2509062a1c20488b88693019c1b9432780e2120c574427380e20f845be425388ea120c57740d788ea2bba038c0d7031a01c406b82d304e6019c049805f17da094a139c0670126017c02d822d87d208b2129c483151501c606b818d01ae024c033805f012601c46b785d10b5e3144234848305a62fb454840d780ce09cc02f847501ae019c139805f04a611a45ec40d780ce09cc02f805b04a635bc2e885af064e019c02f805b1ade0b0c06b427384a60f8419c83dd06920f9c1548097064209cc29c867887cf120c23a8b1086930f7412983e117aa0d24154809704e50d261f083dd04a60d245ea43dd84a60f8419c83dd07ce0aa404b832104e619e41f488b305862fa456243e784a60322193c3e7064d0f76099825307c20ce41ee82a9012e05941398635034604540788a1287bb094c1f08e13118211f44864253806a332c129824700ce017c24184691625094e01a824700ce332c02f805b1ade17442d78c51058610bc093825307b910be2f08483114d106606488b8882f37845f44263916a098c4694413966a386c4fc43fb97022b041318b5081e7045407943e180ce10441b9cccb00bd0d0650a89828513080471a42539ade174462183c7051105560648b7e80bf016c129800500be0d0400e835102aa0e6a1a8c47112c10d064d5898302ab35bc2e785b902aa364214fc3fb1301094e002805f07c1085e1008dce80bf016c1a0805f042e118c192825306f6355c6da4253970e0b4c485421788820c946b785cf042e00741f8824108fa2baa10bcd6f0ba630942e785b90ba216bc22083c703160c941058a35170d082e10580c880bf0d0402d805f06a2085c14f82d31ade10bc483421780be007420c83c7183a17841f980871ade17446218253024e))) (q (ReplayFast.packedGroup 6 0x1f1a0a2c0e50f7605144ca40c18a9a15944274049814600e402480c083d7190c039868c83d3370428789d283c307f401a812700f9029e14b80a683bb00a461441d9997215ea0e4c03100a1070e140840b0a5506ce1e783bb175106b603a8b0109be2c0a0c8c2070895061608a815386fa0d5c1df812d02a60e1a0b9ce070731059e1be81131b6505561de884882a7178c00181b2828b0454490410180e6199a07ec3b70aa9035e19f844881ab2fcc4e940a7829a047a02fc3010792058a029c11905ed0146051801e80870ec42aa401981ca03642a18a2e800b071c089836e800300146c18019014e094c05380190002238c02185590515010e00c80a702890066002802b0032029c000804301920544390847312260244234890d03b230ac23683a91ab224540f581a3062e2234262823680870064053800500020ac427f804300a230ac1c8846d0ab22442028c005056213fc053846908fe245a021c019014e010c10588c48087001415884ff014e11c406b4019800a360c00c80a711b6029c00280431b4a1744640806d0226059a021c1850009006600c821f000a00040c5815100a6078400c8001014e00140a889010ab223fc23489028033029c00280430032360c46d40198086001400c8051014e047446482df041101460a98043014e001418688da808700141418043000a00040c5805100a730f468181ac80a30014000818b090603f2021c051014e010c220847d0831010e00280a70002014c65b861f1856106c2a385b9008501462138005193232042e883450a8e16e4255887b014e00040c581e100a2010e257818b117a11c4241896d06da010a028cd6703b90066053800500020064028830902020464089805b02ce008c23e805f01aa0efc12e4101800a006402882f3014e1222028c4270033029c0028001003204240aa810116fe236c100802319f20142080c109014e001408c811300b6059c011817302022e120b9c00500020804708805082cf168c4414155803204240538005000200ac0f08155040203bc2db854500a206440e181c880a7187c1c18c2a8033029c00083370032054c46d88e1077e014c100803904aa04d4352863502e605bc16d850707ed054e17980048033029c002800110f63264255835319020f942e8834502ce016c09a80190191014e05380050002014c02d809b1b1222e4470820103d20fcc6e7815283d3000405388e1040208d20eec0fd0359072645e84851209064645e848311fd059e0e48a15079e055410b8904814f018c053405f823a044c02f40a78322000410c81dd02ce029c0028311073a1104019805b0232045c08582bd044639a43e881e913ad088e0c68ae8832300040c8821982ce029c220847501922bb20f4c04506f1059e23e80a780c6029c0b3847106e9029e03182190002029c0ee83f305120af400281e90002029c0c8c1dd000a01b464085d1068a0c4411740a78432029c0b3819106ce00120c8c46915d9029e0b380a7032107a608b81e8814f029c2388ae9042b10fc20b8aea814f00040ee80a703d1064610a8001000a08641118b0f0232044c08e819100b5088e2348166843311c40b3421582ce11a410a847115d908562348005193211c46408b0f0ba22fa458b420b800a0ac4238846d044507862fc800483870fcc6e7416780c6059a0c3ce710a8d059e0e18b8d0386059c000800503ba061c59a827b03d1070e06481c3000a0ac427f8321000a0ac427f8485047d06160c2805a8387059c0e181e0841304740ea41e1800207745c081e103d30c4402d41e1830a00120e1c2730009061e1f9828882cf059c5c5818702cf059c58f81c31642001415884ff090a2f920e1c005056213fc0cdc483074906464f082bd01c61f5a0b3c1671716061e2418af082cf001413e816709062c4a0b3c005090634c458d40a79cd2001202fc9d70fae0af2002c05300be00142318982800b110400281590002062c02983f1019226ac0c383bb1b8211d40c8405f80a600140e1805f00a600140ac829f0002059c1f981e903c211c4236896100ea066c1f680a7123507861f981e912ce26ac4b98485031226e449483ed014d059e029821502cd070e0ac801d0682061a0c8c5d10b9e174c2d785b9184a082a053ce171b9234fa052c0a51c9a029c1ae405f800a056402f8053032211a41a04191800a056402f8053042a061e00e8212800b061c00280530322084a002c00500a6061c72789b4830f001402d818703c2118c10c800103b2092403180530ea2070c6ac83d1034607ac493826104110866231805300c6268c43a8da50bfa26020f0c00500a6118c1f54187800a014c23481e0800b014c002818703230b7c4d541878322000402d81870ab211c41b14191800a014c0c889a51b4a17f44c14191830e0644000855900a60d420c8c001030e156402981910805061e002804100a6061c12f89a6830f014c16f84691355001602d80050002061c10c806300a6059a10cc1dd0621061e000805310e621dc2ac845a800b014c1428063042900060c38001000a014c2348952830f001410c84090a7e16bc30e81870002014c4c1421984320014000828580a609e623488768433018c000800500a60856234848312cd084e031887680030014681821504260b8c6df825f0ba200042a44215842a084c00284691521) (q (ReplayFast.packedGroup 6 0x2d2400a851703fa02d428b8131046a0a441838a930639034e109802704b2034c1f2897303d20bb449440f983c62502073c98303c62bc201bc0090a2e0f5c067846d01ce00dc07ac00115f900de23683b901ea03e401b8213011607f43284037877203d41a282590ba20f946218037134a0fd44b940f981f208c410940f983f60ee428b802704b20f9422584e505aa022c6ef82cb046903d60ef894081cf11b44c181df15e1033e1aa80ce81a70ba43b240cf88da03360008b6a80270f642ff4009801203341428009019a2f045b8801300c638dc09d85a311e607544cb8a03004e0444270878700de2acc00585470ab216e45de861717250336004804b88da012a054c1110536338c037820f0a9e151c223853717d6051c07a404b80022e9a009c0090096004c5b88bb3015207540788c61132d02a65e0851701520a0a009c04b0012004c07882808153048c0a68091061e38e2025c00901522dc4501804b1996265a025cbb3009607540e08bc080972ecc11d899700562f0411d899702260a0c11d8997178220cc4178091056a012c10785e7156502a600480a9019a11b466589aa819b12140ea80cd08da2f441048a10819b019c1b481d515d62dec03184ef04d102a6004823b0502004e242800908da09ec58d8bd10ab20f140ee8ac68013004c23780a900260024066819500c604ec2d1886d130e0b7449040cd802602a4066800901ce03940678af50b4610fc4ed842506fe034a067c5a300c602a4072801308ce143428b80f90ab20394015850d0a2e040c270888713f605cc03781090a0a0cdc1da8361019e139437986f1071a02641b580bd04ca095a0b9c54f0a8e14dc0e84103887e2a9c4e7837f0536034e08880d281f3018c220833901f20b142708e8881f302d436740e7847638dc284813d09662572067ce0d0b720c2a004c0cd0152004c004819508ce05cc0318559019e332c4ca40cf86f6332c191898710da25240bf80ce801302a400480e5019a004c28b81ad0646039401581030ab2137c55884e10b462802067c43f198608cc0734009819a004c00480a90476033c3a1899512ba012c03181fb129221b401282af0b5a342c22640cf819a0c8c00480a9002603e40678b0102d70abc6c740cf812207ec15a8559041e05ac55880cf089905ae0fd82af0b5a05ac05b40f988ce20dc07c4195999625720b9cccb1331040e23384a081f3119c28b819b176a024415a804b06f6083c2b48228819b02a40098ae704be018c46c80f916c2033402c82ef06fe040c4f840cd96c22364286833706c20164378837f019a0c6c4f840f980c623642ac8a9d004a2dbc1bd8b61064a03e40728e79199625e207cc091056a083c2b440a988da004a04ec00115c9004e00980a916ee065404e8ab901f2332c4ce40f981ca087c28b822f02e603e447c417381ca210441f808d0b4604dc18880e31412044459b8173178d03e667a8b98813b004c054819501ca0bf45bb82cf133a08bc5bb82cf133a00ac07285a3007204dc504837f19c6044414d820f00de1f742a78547049a16845f582c101f603e4275809d028e02e4223839702e21a7a0cac0a90026065455c81bf047626745bb850902fe072c47c831103721da460041cb8a1206f43b48c32837f02a4009819515722ddc420883f0a2e2ee40e588f9056606fc5e341cb847633fc4ce419581520a4c13080a916ee004c5dc837b177208ec4ce821f0a2e066c12284eb0056374c08985a3141102a624280138012004c584806311f202a407281951572332c4ce85a31412073c2a385b9194906560728b7700c638040fb8559133a08bc2d1813714120444099c3390d1d02a60488b77108207ec18782390372012c55c817f053d012e04882b5043607ec18782390396012c226844f032a13ec054401387720a2c099824904ba004c61582b682e707940a7844703b605d2009c02d06460ee409d8355042605fc2d1892906fe05cc4c880411c1a334c00985ba82e725cc2d18929053604dc0318991066e0d8434d86a3092605ca12ecaf100c604ec4718983004a30a2124c28b02660ee412e8249152230ac15d4249877204ec61589530ab211fc4d841338492062c1588132856f332c4b342b186aa00b466582b0826704cc66589828493097415b8b13057a2a4412482bb859e259a124c4ef04910ade1aa8ccb0426009c158c9a512e613bc1f14293840237ca145c3b905260a2c15842b3811a0c4409a80e3029e32ca158c23b1856259a145c51705150a7e163844c8527145c578828b812207ec18782b505e2193428e865484bb2bc4552855904b90a16581846f17810a0e2378b02850311b44d5427b88fe0f2a12ec47f171504ce5c08aa5166a35a46058132845f09745dc419b833608bc13d8b0484fb00ac73c427b88de2f1a139c02300562362134c269004600ac23688e284d30f141d38dd306fa11b4508426197720ebc5e0425f96e6119c5bb425d89be2f02117c46709022c220cdc485033611b45904131845e1a1428c8680800b019c00240a5826202920d0c5150341094e022845284930dec01583ad023a374a11fc05b14a9068626b8293034108de1b883bb0bb508d6338851d0d0908be290851b0d11088e0158dd28433282c5dd8139133d082e10582690dc9082e10582bb056e1b8a105c6dd05661b7a104c4ef078a) (ReplayFast.packedGroup 6 0x5442d183230262118c4c88439029e24a2067c3a9185502761bf8d988037027400d80091c26000404581d71741031e21c80ce813b002400d8e1301160594191809d168204240938001173a031c2318a0e818f0dfc231834316a1027623183fa8037031c004809d09d204ec00d82c2827f05fc6738cb6803700045d18001003604fa09dc0011741027604e8008818f00240a8809d804e00046c889888013027400480c681ff03fc477412982c6073a065c0cb114501ce13c8872801301cc0048d7d012501860da837f1979002603980610012024c094813b00b504a60008b6b00022d942318b690ab238dc1d98013165604a45b6400992f600244c1801d12ed00264c181ff02aa156471b896b12fa00241d98985025313fc094416397de06d20aac1a91305053e1bf81aa827f11a45cf401b887e00040488559155205fc61e854f0a6e07b410782b5167606d44fe814d003504ee01183148263118c4d54129862e0f44296852f05de37fc1054123824611a41474123802626ca08ac2ef0a22140416b407380e60272079c0f313bd033e087837d019d041e08d811502ad0416433885f030621d2081c61b111503d6089837d01e903fe23188ec81f30004477408590be021443340f78eea0e0443a81a3111a001407ac43f05360cf4110408581fe218a02ec05d0355006e21f8ccd0106083c14b80850036041a071c5610ac6155c6128a3d01ed035e0098974819f038c2454073819a033c03980d708c6064c07a80f901fe069c55140ff86fa10fc0da8537067a14ca07cc1a7034503d607881a713ed01ce06680cf003a022c0eb807281c70a6c10640d7812e0592067c0cf000225da067c105018f000446b407388c62da2030c0cd000211a45b3404982520954024404b8d721a54039865680430114010804b00c102a629b8394812700045b1404781260024023409381520dd40498479008d02a60498485008d024e049818d15cd024e049818d16e9024e23d8046811b11c42418baa808f024c02980a9008e01d44ae8967011a08b44af408d92c20ecc6dc80c712b5011e0548053008e023409b84711a3a26e2046c0a9008e02341fe40c780ba035a046c0a9008e033c0548053008e031c071808d1c9631fc129842b076611c44d2895306f60d5c01685e909d61122067c471135502a602980c70152033c03a40d7864a0dec6d785bb0bde0cbc22b83a0815302a400080d701b311c45b540d78152000402980d701a639bc5d440d7805639bc0008d911739034e1e8834e8153014c023807515ce2c24581802b02d62c041e884ff1c42276c68e813d01520392023c053018e034c022808d0062038c63f81370b562f4c1b28d1d1086053c0ba804705ca3252069c0c700a6034c0678bc281a7031c0698b6f16ee0dec022808d01c6180c54e8b61064a2f3a069c0c700a6033c1e08bbb06ae168c10c40cf808a02340718e4b18fe180c215844d01fe1122063c3351c950306000895a8157027457340a58146366c0524095876e34d2029c053019201ee5ba805f80022da2029c0c90699012e172816c806f0dec02940159c1630f2009c037002600541424037802600540048bc1003a2e4a00ac04b0027002400a807b00be02540098037087a03941de80ab0a1a11bc4ed8425021a052c56882770bdd02ae5848555141100de28b8036802702ac04a805f00f60ef400a80090026143406380cf08de257428b80d9063e110c06040cf888617fa063c015001201ec02f80950156004c21f850d06460ef4063846f13b5004e1de85171612267418080cf00262822060c6eb09ca035a009ccb70a9a159400980c101c9033e58385a91b8d02ae04a801501e9025602f81e300f60054004805f015638dc07282ff077a0254216802b022e01bc2a685650183382442740959c6e0394067801d05fe0ef41ac809503ee034c06089211292039e4e98c930369030601580c100dd034e0a589fa812b38dc07280cf0a1a0ef428b84430129033e17f83bd133a045c64c854d0aca213c0a3814b1cf9031e1bf814b051902ae00a800916ee00745b0405f80f60ef400a80090a2e0f5c02f80e505fe031c055831f01a6046c27780cf09a21ba42f185eb09ca2fac2dc85670dd614345cc80e711f2021c4e98de91411039e6c9839f02a9034e5dc846f1601033e17f83bd0a2e0dec27786e909ca1bac28680e7133902ae0ef80c700f6005402f80e505fe02ac4ca811700c623c464c854d0aca314a055c0cf0646046c27780aa819f0ef45dc899d06f6046c2778222818f01ec00a80090a2e0f5c1de8b7701ea143406781fd0129017e118801500f6034c07a805f08de2c04063895c80bf2ee45848231133a04646d0854d0aca2c1c02f8a09028e0a8207acae708de2dda069c23101a6002403d801501ea018c00e80f9132a04fc43640f99722031e15780c681eb0ef45dc899d06f600ac08c806311f2361c6e9854d0a3e15940b1814702960a8450440e780563752069c00900f6005411880cf96de145c1eb897902320dec5bb850d077a145c21f806311b209cc6c38dd30a8e147c2988625044a188a03dc015001229ac03d8009002a29ac05ac01d047d025605a86d680f711bc5174015890a005201bc3d90129005601b80cf001211b407380f508da0ee407c80d303fa022c03b807b002a0e3c22740158116)))) (q (q (ReplayFast.packedGroup 6 0x45034163800228220adc001139d05560008a0282a70004500414f8002282a09dc001110d04ce00089fa825f00044ed412d800223d2091c001177904860008bc8820f00045cc410580022e4a081c00111cd03fe0008aa681f300045ca40f78002261a079c0011721037e0008af481b300045cd40d7800223c206ac00111f5034e000889a819f000445d40cd80022a72065c001156503060008a888127000455d408d800222aa042c001143902060008ab080c300044a4405f80022ae202dc00112f1006e000895c801300043a140058002011c51740018002020403040018002006c002805b00122644169805e80b7018402d8081800200247378ba680c30024066405b801200040028c5b1321006e5b5800980b6006c734800880b7016c0048e6f0035016e0028063008e11c4519401b8002006a017c43f042204fa004c08d010a02042388009000a00bc0438b4b00c60af459c810905a637a4002804700b6018457b815313b10186030802d084635840794085811a001403180470012016c04280c1005e021c03c8b391696008404983d50196000433882fb1655032e10a8ae481830014031839a811b001462d808188e20202042c159078e30da02fc001155a00b400080ce801300140c6805f0012118c064838881030024060407782fa0722030c9cb03122a3200dc0090035017603983d2803711c4572400980c60016002800900020362002c061054a017400281690002006c02e80610109006e03082a50035018604680f901a6023400080cb00c20204435808b00ed020603080cb010217fc1d48e1f06a630ba040c0cb04620234000888510d6020402d81b711d50206238808080c3032c118806081a711c402e4061811a0182065c4710009027621f809c811b032c00d80d3000212140468bb119de0f941f9819f1559034e00d8001004e11c4067cd911745032e238801a8103002400d805d000a018471b800110d60194476407383f6045428081c3097d018600088e90bf221aa002c061000a10f404040058002001400d80730011020602e80611afa0202042c86b02a223b2040c0050036002404080851102219c46981b703a902161e683450ba2021464080971931021642f81e910e1020643088a3112a055c44f809701a501ce02d8e6910d50186039806100ba006c00081e101fd01ce002801b001201cc4378e69113901ce00d800900e617e443340738002001400d800900e621ac004811b18bd01ce274886080c3006c030800111d10186039801b000a01740048061011609d40eb80cb07be0f1c04080c7122502061be80ce80e7006c002806100ba002403988cd113a222443788fd01aa3262039c06100e6020419188811116217c13e888e81030c8c040886710e2037c10940819b42151c5f5808111a6274c4854081836e040c0ea407390c2228c44a81c102ad018603088cd113a04344444061820e115444a40058b460174610800500ba006c0048061010a219c46981d511020c8c21f8d1f0b5a18141a98c5707a2035a030c00500ba006c004808110be21c41bf829b0646018443a84391aae0c642dd85811b2a39044354061864601840394081812e019404080f7020a2234484837f019e244a082c0970ab207dc09b813281ef025c457887d06fe033c45a408180ca020444684e11225025e08881c6810308b4009891709c22242002c05d0036020413a8081000a017400d800901e2025c19180f711fa2224480837f053610e41a185cd0212160456c81f102fe22b207bc0f708c60aa413140f7830a2232040c5a30101021618188668103002400d805d000a0204082800900360174002808100ca244c00d800900ba019407b408190de0194480400580ba069c004805d0036168c002886f10ee02142ac8266800b001404088cd120623f444480d386fe033e14d843f02410206002802b0eea04b202ec01b00ba0204067843d10fd033e00480c9019e08c402e40cf819e006c44982bd03d222fa067c05d01021654044805c8103006c45e88bf00360204462405d80360024432805d112635d445f405d80ba033c00d88650036231400480d306b5033e00d88bd001217e443240818862002200dc01b0012032409781230036033c2ca823101020af40008af913b207a402d412f9996048e00d8001019e00241b9895a819f006c00480c90036033c0008af6819f002400d80cf024608dc11882bd025e04c60938b431bd104be1a285d10b9e041c098812f13bd04c62ab8323119610fc14d8b1b047a28da097c2af13c9048e66580cf80360024013815b1c2639bc586405d8192002200dc01b1afa017200bc12f1aa6005c1cb405d80360024013805d0246000406781b3068a174464085af06520cac1a983e5026232646e381170eca0e2c4f441318002004c4c940cf80020c8c067898b132209646e0843f07ca173c68f82ed123d048e02d81230002034c098813b176211fc5d5413b81a60004234846d175904c62ac8013155e2ec40bf8e370b46035c3c389fe8247016c19180610246024427f83d1062e14bc1e881371cbe0fe40bd40618ab2004c11689ad1372255421f8e370b4625d4030892a819f033c1a7405d8012017400081311cd2263a098c00102a2027c4c8405d8262016c191805d000239bc5d2405d8b4626a44c78927136a0dfc02e413180b6) (q (ReplayFast.packedGroup 6 0xf61918d650b5a16c401e802f06fa044c117843f0b2500be0b182af02a9000607285a3000200bc0b0822e805f00bc02d80f502d900be031802e807b359401385b30b6e30242a88e1500de0752017c357005e35942d98c091c2a21ec0ea402f8426070409d4003814e000c017803d03ca066c130808702e6066c11880e51bd2075c6248152807b079406b802f033609840df81e502e608c406d819b042200f409385e10102094c0de8cc0807b08440b980e505f6036c111822502a609646f2857b0afa07bc61285650b3e377402b815d00e200fc01e81c5037a05242568250805f01dc03f819b03ca078c0df80a1009200bc04040a183c606fc0158045039205f40f280e5049a33aa03fc07f0521003e266800f1a3d01fe03b817303c6054c08581e5033606fc073807f08de076a03fcc990a9e14dc01880450466066c0ee850104222fe4210825302fa0a5c1008255003e01fc2e180a10399039e0f1817302a6042c0f281bf1932153c29b827280ef035c13c81e28007029c03b8003082901de05381d3000701dc0f48003030608c400d811901560c8c1ab8185087e35e203bc00300ee039c118811b045e016c21f811d00920834087837d050504761ab80611bd600b42ee411b8232058408d825504fe165c23581b2823704646f7854f0a9a14dc60482951c2a09da077cced02b5039e03b80030462039c109805b01b635942db85451a3603da073c597038e008c6c380c78a96030e6128609038501de001821b00ee08c410781ad064600ac1ab80c302ce055c0e7837b00922f3c04240c38756073a03bc231041e034c61e854b0b6235940d6400380ee000c20a40778006074a010c0c70471000e00180210036060c0f480e500ee021c60e8de900f3061406080e7025d01de07280210306046c06780ab06ae009c199818480d306dc624816c8043039403482fb0786000c03b80310042030c02d4021810e01e459c83d5004219c2061c35706460394034811b000608bc21f8d7903a901de07280690186067c03b81a6818701a406181c701ca327c2b18c250ac215e415f81c28187039403b83570646039408d843f1af2072a03bcc9f0abe3592034c003041e086c072807701a6039403481090bc2021401281bd02fe08446f5857b182215ac2c3818f0572089a03bc21b010e37a40fc815680d3034c0d68d650b66302470a81ce8007000c0c185970155000e072824d018601b42a7853700d201140d68067034e000c5fc8077050d01a6072824d00da151c034819f02060c9412081ca818703941268c5e80d3008c034854b184a030c0c1860901bd030e01180690a9a159462f8c9f0359029e08e80a70186078c11d829081870794061812903c1030e09a804703ca06fc06b80230336030c040820101de16d42db85370aa202fa0e9c0c9034e03240e941d9806a016a0e9c46500f5029e0538052828b0c1403d40a7823a029c11d8047051d029e05384e9034d029e08e80a7028a0a340558d650b5a0abc0c241458626011c0a284e903b1029e14f80c100520a340558d650b6a14dc053828d1aca074c2db429f808e0a7c0fa808c853f0a7c150814d023e0a5c61e854f0a6e1082150ccff02d90a7e0898c5f052b33b4066411d823a014a148c1e103ca04a6232819a823b04a4167811d03c6011c167828f842608bc02d8d650b5a0abc0ea411d808e047406b8279804606fc61e861f0a8e152c2dc8c2508ee03ca08ec0e5023a0584072828f18c209e2001c2111be2000c671428f81ca04741478c5f01550a3e08e8c5f03b300440db412981ca04a40cd81d9199608ba0ecc11d02c3317c0d3412982520584665806082c3058466581e282c3011c0b08ccb04250586665801b00b607646f5412981ca011c147812903ca035c07981bd1bd630c4650412982c2153c09485371bd6029e04180a7025d0a3e023808101820234065801180460dec657806b002233a2146c047019d0a2e02381ca836308046bf40b9814606c405c409986ca02642d54287841a04cc69c816c818f031c0b142858216056a141c3231ab502e6627828701710a061a6807a821f043c08c820c84fb0294072427b83fe031c0994279808e071a13bcdeb019509d6132821280430b2401041ab864a06aa134c29504d109ce6f280e484d3135c25b80bc84cf11ac0964265841201940e3426385f6089a130c46503c1097e0de8084828b11bc06a40018002051200cc001003109760008c7284b30004214425780021032129c0010f39093600087ca84930004635423d800231c211cc001179508de0008bc6846b000441d4233800220b2072c00101c908be000899c845300044cd4225800220aa111c001104d086e0008a6a843300043ca421580021e62109c00110d9083e0008936841b0004490420b8002267a104c00111ed07fe0008b9683fb00045df41f1800229a20f4c001161107960008b0083c700044ca41e180022eda0eec0011051076e0008bba83af00045d941d58002265a0e8c0011785073e0008a648397000447941c7800223620e1c00116c106fe0008b6e836f00045b841b580022de20d9c00116e506b60008a488353000440441a780022dda0d1c0011781067e00088f8833700045dc419580022f320c2c0011605060e0008a2e82f700045024175800229b20b9c00114c505b600089f082d7) (ReplayFast.packedGroup 6 0x96001815900160d4c03b401f80c6000c1a98077003500460ac8049019e00440cf8159042210fc21e800b027e084a008c19f027600440678c49039500460ac80488017000400880cd0016016c0c9801f04060a0200fc00b1b1a016a005c00b038e30f400f80e50016071c00880cd035a152c61280370072008c0d48119021606fc012816c806f01bc00880cd003e03940058067043e026c01b862d0286000201bc2010289007e0d3801f016602aa00fc1ad022e002c0e38023034e335c2a68565014200fc01b80d7037d002e00880cd001606b40218063015600cc02281a7087e084401d854f0b1214dc0f6817d003e02b4058830500f602740dc81b0807737bc01d81be8087039408b80630156069c00080431a5a108201dc1a91b4601b40b6811704f900de70b81470a8206da012c03b014900460128011006e08c40294037804a02ac0c5800b035a016c0578353036e00dc0df8d3f052e02a403440258022018c0e3802500fa05b403985370a9e05a4035805a80fb018c0e38025002206b40b4805b00c6071c08580c70c1501ce008800b06a606b40b4805b036e00dc0df8d3f052e01a2008c01100df02d405540698106069a021c2971a7e095a008c0e5035a004402181bf087a05b407e81b680870394034816d035a010c0db40698022049c07281ad034e2ce40e380299bd60844608858700e50046072800b06a606b402d8029022e01bc2a68c09002206fc07481b68023039402d8117005201bc2a68565002205b404a81b68023385c0a38c97036d002e05a8011035a02d403e80ab0016016c03d81a7046201a4072407d8016076402d812718ea028c05d801100f608c403e85e109820b3422440c38016016a006c1010d79002e0db800d01560044050800a80231104029400b801a02ac00181c700f6069c0098011036a002c0df403f855a05b412b8c868017002c0d68003038e008c261826f01ca0424092806f030e05b2007c0130369002e00680ab0016042c073816c801b000c0e38023034e030c0b6800d035a06dc085843f00de003c2a3400d818605b40d3800d00f610dc01f80e5188a151c0db832d038500fe0d3800d00f6030c0b68003038e008c0db803f037e130c20781b4807f0dfc01f8180801b06dc00181c70046069c061800d02da38dc0df81810a8e0dfc21f81fb012207ca006c16d01ca095c088806f0a9e151c29b8beb1c66003407d837f036d030e06180dc81cf046408b81bf1c3e039206ec5a30359030e0ac80b5834e02ce00e81c280e301c4000409d834e01ec050822708d602740d940a18422069a005c003038e069c305854b184a153c29b802300162fe204ec3f306020bec0da821701c9002e0058c79038d0016095820c800702d4031800100060014055801b03d20c8c0c6802b087e061404e8e1f025e042c68f8cde813b018c001818503d210fc05a801b015600ac0c68323000a0004072811700de151c68f843b025d000e0008003034e063406e80010006069c0c680a1196e151c5f580c30876058a001c0a1000611bc0da8cb70a9e14dc2108001031a0274072843b047902760da807103190176676846f0125000e03180ef000210ec050800100c6011c07884ff0006027402e80af82da042c076405d815e017c02e81a2815f32dc2a7853701ce37ac142409d835a086c0428157039e0c8c24a400380c603c40008047000606b410d8157039e0c8c108809d01b9000e050806301e2000407980af02c6042c0388002815f32dc2a785370b1200ac019804504222fe40be801f01ea01c407282fb0732089c23580b3015e06e40bd83f31b8503d667180dc81e7069c03480dc81e3018c077c18d050103b60668ced034d039e64c854f0a6e151c015843f01de003c13b40dd80e20392050c001016a08bc0ea80b500b606340318047041e11bc10584ff073203741068c490141037605a805b0876063206bc43f035a06dc6f7837b0a9e151c2988537049d030e03180470436274c0d140b598b60002053ce3701c902860a180e4805b00ac016806080bb0174085816300c607d4097405d80ba058c03180ef025d027e0b1801d0265020604f810680ff073c04f81a280ef045c43d4073837a098a038c1430a120e6202ec3b7029632642a3854d0b8a15941d187d910f5000e076804701ca000c64c81a700d206b2001c54f0a9a14dc2b28003012a37940d14003880e086a000c0030002066c079801d0b4603cc0a9806301ae10fc0eb802186fe06aa000c0030042000202bc239003a07fa010c1df0116018c0b280e5004203c4093802f066e0f541e189e28043022c0b280e5184200bc1e1827b003a008202ac20f0452027c11740018002000a01ec1f102a206b2000c001009a0124017811900790136117801d01ed0126031819f003a040a01ec0231b0e152c62f80c2805f02d410d4007839e068c02a81048003024410f800700020c3c01e802f029a047c151804d01ba08d40d48151001100be0318275005e01ec0d3805b02da008c089837d00de00fe2a382d9038500be03182751aca16b4017837d007e08a411782d901ed00fe6b285b3181205440898e1503f900f60008135061e024401e814d00ba05e201ec001026a0c3c048803d00b605b408981a703f601cc08a83d3036e0f0435381b4807b018c1ab803d042604ec09c83ab0395))) (q (q (ReplayFast.packedGroup 6 0xb400880410c0a00d42da85b706c214dc2a88021017e068a007cccf002608b40074013805a004401781b7002a016a003cccf026e030c017826f005e00b40038337007204dc04c85a318ae0e6427c850901ca0aac00f817704d606740cc81970025007e05e816f02e2096a009c1a502ee107400984350241001e0118001199e007c1b0802d0022010400383530069007e010801f03a9001e0008023005e04dc137802d0022333c0098006805300b400881d5045e016410540238002333c0168011019a008c0208cfd00b5007e01680290021000e005801f005e000c002820e8007000c008802f0436085400f821919ea2b8c61e8cf30c3e02141f284af0a9e151c2a581b9038a06ec29b85b9184a0a246c983311a3603942108299068e0314202829c8007000c1a9802b010e187c107402b80060d4c10d801f00021654107802b0c0a073c2da83610a6e352466e4007800e00ca017c00701910096003809a8047001c0554021800e061200fc00703050076003821c8037001c06f40178036001e00f8001000e005c010801d0a1213fc0728013036a053c0ca84e101250076011801f003a00040038017002606d40a78195064610fc68f830a8047008c00f822d0001008e011801c804300842ac801e8043009400e801700c600440bd8237087e008407c40258072007c0fb801d00c6104419d81af004a008e011803a804b007c208801d000204dc01280991a3a041c0ca82690ddd008e011802e804b007c208801d0002024409b80991a3a09a4692867b01b1007600f8001002e018c0aa81a3004a06dc00e81cf026e00c401c81f70ab234740d08123067607442678105035e09b2018c01f002e05540db80070346000406584e1014d00962a585b1003e000400381b7002602dc17381d0803f001c0188025003e01940db402580c6004401e8037004a00c201ec03d006e008c11f403d8062001c032803700c6004401281c2803f00c400f8006806f00c4003801702a205b2011c0070216018c008802306fe318c0a580e28063018c008801702d607f40ff823906fe10fc0d5401d9b8e001e01880371996022c60d8057000e002c00e84450075007602f801d01fd00ee00b809e806f03dc031801103aa38342dd8017041a0dfc19280311aae08a2018c00100c6004410f801901ee005c106803103aa0dfc01b822d041500de0ea8059045d00c610f80190099005e2d1803b005e0004018806300220f640038017002600dc0708054807700c40ca801d01b100de017803101b2004c01e4031800200dc01d83a90016010c01880e51c2e051c01f8d7d00a900fe031801102a207c406d8117007d00c60218037001608ac0188054808738dc01b802f01ca018c00880db043e006401b800b004e00ec1d480070c0203dc08b8e09007d00f604080568077005c01b812b1c46015401e8037002e04ac711803b00aa018c00880db076e385c69f800b028e0bbc01f811705c2039201fc2f502bd00ee03f81fc806f02440a68317000204941e88178802f022c11580168063054402b402588720082008c011004a014a008c01104260094004826501a5009601d819f087e00c4008821301ca00940e385a3064604ec04b825d06fe0882018c001027a34740098030802300dc0088019041100de00084410496071a008c037043e0224008403b8012034a01bc5950001004600880d2806b009c66e403381b2082c0498d0100e900c606a800902ea00b603180468053032c67a81b6804b0a2c03181ca803300d41238ccb030600360028131004a00042ca81410116178403c81e8800b00046658131000a055c012821b1bca30442c3857b0ad6002c15681410bc2003462d80d2801b021410d8211043e009c0168d6d044e0f946778018800b00940988005001a058c014803102b500360128005009e0bec10f8ccb02620ab4086829b0062003417c8591006e06f40f58032806f009402f8c4901950036012829b05f600dc00685f6806f00c4012810d000a013c17d821f02620ab415383ff05d6079c025821100be068c0de814b0d5100ce35685910d5d00c62f08141000100b612f8182804b08c40724009801200140728159004a000c1a980630002316c005801b045e0634149802d00c237ac237857b041616c46fb8cee804b0024001835302b2187c0054009800a03940ac800100120824008822b0426007e0a8800a802300240ac80c90015002600280e500e20024067819f04ce056400280e5001200440008509003e0914046401f819e067c6f5846f0a6e03542a78dcf040a084c65b800a80230d4c1f2800501ca05640058231070a084a004c00501ca38dc000400582b200140048049019d00260ac800b00220014046821f0192067c000846b08de04b469980d4800b0044000801f18b6000c1a981590016001403b8008800b0564001800b004a316c019883d06a6011403b822f03aa3124106800500a2028c70b8d2919ed009662d800306a6018c0ac801b022e21ec005401f98b60ab40ac8061022e002c03080630182000c1a9818d04860f9402f805d09fe0642008c0010022316c031818b055a0564018800b031a007c17d802503aa0edc01b81090492385c06880f706c200ec1ec803f040e1b0a01fc0b91a1900ee36980b90dcd00de00181d500c60ab407b8e0706c2062400282070d21) (ReplayFast.packedGroup 2 0x640094001800e000c005802f001a001c0058003001e00040048bff0a7e15e46f5822e8003001c005802f002a0004003800b005e000c0048027001e0b4430081d4802b003c0038003001a0182009c02f0015003e0038003011e0022003c001199e168c0038353002608b4007801503aa08341bf8028802b)) (q (ReplayFast.packedGroup 1 0x41c00e8392800b00040e1802d00220004082800301ee0c8c08385a3000a04ca001cccb000500161bf8cae8007004c00280188003001c0078001002e) (ReplayFast.packedGroup 0 0x2001411f800901b6000c027802500360cdc314827101d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23329 : (runProg 6 (evenMask 217) (s23329,get4 s23329 0) p23329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h56 h71 h74 h85 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6529,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1139,(R Z7371 u104 104),Z1139,Z1139⟩,Z2594,Z3816⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z6768,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,⟨(R u27 Z1398 27),(R Z7486 u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u56 Z2877 56),(R Z4886 u8 8)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6871,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1626,(R Z7661 u104 104),Z1626,Z1626⟩,Z3199,Z5866⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6998 u98 98),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z2329,(R (R Z7757 u98 98) u119 119),Z2329,Z2329⟩,Z3525,(R Z6288 u119 119)⟩⟩,⟨⟨⟨Z35,(R (R Z6582 u99 99) u111 111),Z35,Z35⟩,⟨(R u56 Z1208 56),(R Z7406 u111 111),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2662,(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6790,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1470,(R Z7527 u98 98),Z1470,Z1470⟩,(R u121 Z2940 121),Z5141⟩,⟨⟨Z699,(R Z6924 u104 104),Z699,Z699⟩,⟨Z1658,(R Z7683 u119 119),Z1658,Z1658⟩,(R u56 Z3281 56),Z6020⟩,⟨⟨Z931,(R Z7022 u111 111),Z931,Z931⟩,⟨(R Z2403 u39 39),(R Z7784 u99 99),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3603,(R Z6330 u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6624 u104 104) u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7441,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2753,(R Z4786 u8 8)⟩,⟨⟨(R u74 Z510 74),Z6825,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1524 u22 22),(R Z7555 u119 119),(R Z1524 u22 22),(R Z1524 u22 22)⟩,(R u121 Z2981 121),(R (R Z5454 u22 22) u36 36)⟩,⟨⟨(R u74 Z715 74),(R Z6944 u119 119),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 Z1885 37),(R Z7706 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3353,(R Z6071 u104 104)⟩,⟨⟨Z1003,(R Z7299 u104 104),Z1003,Z1003⟩,⟨(R u44 Z2447 44),(R (R (R Z7810 u104 104) u111 111) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3651,Z6386⟩⟩,⟨⟨⟨Z188,Z6716,Z188,Z188⟩,⟨(R u91 Z1379 91),(R Z7460 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u56 Z2861 56),(R Z4827 u8 8)⟩,⟨⟨Z596,(R Z6845 u98 98),Z596,Z596⟩,⟨(R u27 Z1564 27),(R Z7641 u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z3116 57),Z5636⟩,⟨⟨Z800,(R Z6977 u111 111),Z800,Z800⟩,⟨(R u44 Z2175 44),(R (R (R Z7733 u98 98) u99 99) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3470,Z6237⟩,⟨⟨Z1033,Z7339,Z1033,Z1033⟩,⟨(R u121 Z2523 121),(R (R Z7848 u111 111) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3729,Z6478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6540 u98 98) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1143 u85 85),(R (R Z7375 u104 104) u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R Z2641 u99 99) u119 119),Z3835⟩,⟨⟨(R u71 Z381 71),Z6773,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u91 Z1423 91),(R Z7504 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2918 57),(R Z4902 u8 8)⟩,⟨⟨Z671,(R Z6875 u111 111),Z671,Z671⟩,⟨Z1636,(R (R Z7665 u104 104) u119 119),Z1636,Z1636⟩,Z3204,Z5966⟩,⟨⟨(R Z878 u85 85),(R Z7003 u99 99),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z2353 u38 38),(R Z7763 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3550,Z6302⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6606 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,Z7423,Z1228,Z1228⟩,Z2688,(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R u65 Z447 65),(R Z6796 u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u85 85),(R Z7533 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2945 121),Z5197⟩,⟨⟨(R u74 Z703 74),(R Z6930 u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7687 u119 119),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z3311 u120 120),Z6040⟩,⟨⟨Z935,(R Z7028 u111 111),Z935,Z935⟩,⟨Z2435,(R (R Z7790 u99 99) u111 111),Z2435,Z2435⟩,Z3616,Z6340⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6665 u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7445 u98 98) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨(R u91 Z544 91),(R Z6829 u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1540,Z7561,Z1540,Z1540⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z5465 u22 22) u36 36)⟩,⟨⟨Z727,(R Z6951 u104 104),Z727,Z727⟩,⟨(R u57 Z2070 57),(R (R Z7710 u104 104) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3373,(R Z6084 u111 111)⟩,⟨⟨Z1014,(R Z7305 u119 119),Z1014,Z1014⟩,⟨Z2451,(R Z7814 u104 104),Z2451,Z2451⟩,Z3666,(R Z6394 u119 119)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z6721 u98 98),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R Z7465 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u56 Z2865 56),(R (R Z4839 u8 8) u36 36)⟩,⟨⟨Z608,(R Z6850 u99 99),Z608,Z608⟩,⟨(R u91 Z1586 91),(R Z7646 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z3144 121),Z5736⟩,⟨⟨Z804,Z6981,Z804,Z804⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z7738 u98 98) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3489,Z6249⟩,⟨⟨Z1040,(R Z7344 u99 99),Z1040,Z1040⟩,Z2557,Z3746,Z6492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6556 u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1152 21),(R (R Z7390 u111 111) u119 119),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2647,Z3861⟩,⟨⟨(R u71 Z387 71),Z6778,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u91 Z1427 91),(R Z7510 u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2931 121),(R Z5094 u22 22)⟩,⟨⟨Z679,Z6880,Z679,Z679⟩,⟨Z1647,Z7675,Z1647,Z1647⟩,(R Z3260 u111 111),Z5986⟩,⟨⟨(R Z906 u22 22),(R (R Z7007 u99 99) u119 119),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7770 u99 99) u104 104),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3572,(R Z6312 u98 98)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6611 u104 104) u111 111),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1248,Z7428,Z1248,Z1248⟩,(R Z2696 u120 120),(R Z4756 u8 8)⟩,⟨⟨(R u74 Z492 74),Z6802,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1503,(R Z7540 u104 104),Z1503,Z1503⟩,(R u57 Z2955 57),(R Z5374 u36 36)⟩,⟨⟨Z707,Z6935,Z707,Z707⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7692 u98 98) u111 111),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z3317,Z6054⟩,⟨⟨(R u91 Z973 91),(R Z7032 u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2439,(R (R Z7796 u99 99) u119 119),Z2439,Z2439⟩,Z3635,Z6358⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6682 u111 111) u119 119),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),(R Z7450 u98 98),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4806 u8 8) u22 22)⟩,⟨⟨(R u91 Z557 91),Z6836,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1547,Z7565,Z1547,Z1547⟩,Z3074,(R Z5479 u22 22)⟩,⟨⟨(R u71 Z758 71),Z6956,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7721 u119 119),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3380,Z6092⟩,⟨⟨Z1022,Z7316,Z1022,Z1022⟩,⟨Z2477,(R (R Z7835 u111 111) u119 119),Z2477,Z2477⟩,Z3690,(R Z6456 u98 98)⟩⟩,⟨⟨⟨Z284,(R Z6726 u111 111),Z284,Z284⟩,⟨(R u91 Z1388 91),Z7476,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u56 Z2869 56),(R Z4852 u8 8)⟩,⟨⟨Z628,(R Z6857 u104 104),Z628,Z628⟩,⟨(R u91 Z1597 91),(R (R Z7650 u98 98) u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3178,(R Z5767 u36 36)⟩,⟨⟨Z822,Z6989,Z822,Z822⟩,⟨(R u44 Z2227 44),(R (R (R Z7743 u98 98) u104 104) u111 111),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3509,(R Z6262 u104 104)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7354 u98 98) u104 104),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2574,Z3753,(R Z6504 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6564 u98 98) u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),(R Z7401 u98 98),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u56 Z2654 56),Z3874⟩,⟨⟨Z396,(R Z6784 u99 99),Z396,Z396⟩,⟨(R u21 Z1449 21),(R Z7520 u119 119),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u121 Z2935 121),Z5127⟩,⟨⟨Z686,Z6917,Z686,Z686⟩,⟨Z1653,(R Z7679 u111 111),Z1653,Z1653⟩,(R u56 Z3269 56),Z6006⟩,⟨⟨Z920,(R Z7012 u104 104),Z920,Z920⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R Z7774 u99 99) u104 104) u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3589,(R Z6319 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6618 u104 104),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1253 u120 120),Z7433,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u37 (R u21 Z2710 21) 37),(R Z4761 u8 8)⟩,⟨⟨(R u74 Z506 74),(R Z6819 u98 98),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1512,(R (R Z7544 u104 104) u119 119),Z1512,Z1512⟩,(R u121 Z2976 121),(R Z5420 u22 22)⟩,⟨⟨Z711,Z6940,Z711,Z711⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R Z7697 u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,Z3339,(R Z6066 u99 99)⟩,⟨⟨Z989,(R Z7036 u119 119),Z989,Z989⟩,⟨Z2443,(R (R Z7806 u104 104) u119 119),Z2443,Z2443⟩,Z3642,(R Z6370 u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6709 u119 119),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1367 27),(R (R Z7456 u99 99) u111 111),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u56 Z2813 56),(R (R Z4816 u8 8) u36 36)⟩,⟨⟨Z582,(R (R Z6840 u98 98) u104 104),Z582,Z582⟩,⟨Z1551,(R Z7635 u104 104),Z1551,Z1551⟩,(R Z3101 u108 108),(R Z5545 u36 36)⟩,⟨⟨Z777,(R Z6972 u98 98),Z777,Z777⟩,⟨(R u44 Z2131 44),(R (R Z7725 u111 111) u119 119),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3446,(R Z6096 u119 119)⟩,⟨⟨Z1028,(R Z7334 u99 99),Z1028,Z1028⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z7840 u119 119),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3696,Z6469⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6730,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u91 Z1392 91),(R (R Z7481 u111 111) u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u56 Z2873 56),(R (R Z4862 u8 8) u36 36)⟩,⟨⟨(R Z642 u5 5),(R (R Z6861 u104 104) u119 119),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1614,(R (R Z7655 u99 99) u111 111),Z1614,Z1614⟩,Z3192,(R Z5780 u36 36)⟩,⟨⟨Z827,(R (R Z6993 u98 98) u104 104),Z827,Z827⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7747 u98 98) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3519,Z6278⟩,⟨⟨Z1135,(R (R Z7360 u98 98) u119 119),Z1135,Z1135⟩,(R Z2590 u98 98),Z3776,Z6522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1140,(R (R Z7372 u104 104) u111 111),Z1140,Z1140⟩,Z2600,Z3823⟩,⟨⟨(R u103 (R u71 Z346 71) 103),(R Z6769 u98 98),(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨(R u27 Z1399 27),(R Z7488 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u56 Z2878 56),(R Z4887 u8 8)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6872 u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1627,(R (R Z7662 u104 104) u111 111),Z1627,Z1627⟩,Z3200,Z5872⟩,⟨⟨(R u65 Z859 65),(R (R Z6999 u98 98) u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z2342,(R (R Z7759 u98 98) u111 111),Z2342,Z2342⟩,Z3538,Z6294⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6586 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1210 56),Z7407,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u56 Z2665 56),Z4527⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6791 u119 119),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1476,(R Z7528 u98 98),Z1476,Z1476⟩,(R u121 Z2941 121),(R Z5149 u36 36)⟩,⟨⟨Z700,(R Z6927 u111 111),Z700,Z700⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7684,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3300,(R Z6022 u119 119)⟩,⟨⟨Z932,Z7024,Z932,Z932⟩,⟨(R Z2404 u39 39),(R (R Z7785 u99 99) u119 119),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3613,Z6334⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6628 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7442 u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2758,(R Z4787 u8 8)⟩,⟨⟨(R u74 Z511 74),Z6826,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1525 u22 22),(R Z7557 u111 111),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5456 u22 22)⟩,⟨⟨(R u74 Z716 74),Z6947,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7707 u104 104) u111 111),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,Z3355,(R Z6072 u104 104)⟩,⟨⟨Z1005,(R Z7302 u111 111),Z1005,Z1005⟩,⟨(R u44 Z2448 44),(R (R Z7811 u104 104) u111 111),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3661,Z6387⟩⟩,⟨⟨⟨Z189,Z6717,Z189,Z189⟩,⟨(R u91 Z1380 91),(R Z7462 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u56 Z2862 56),(R (R Z4828 u8 8) u36 36)⟩,⟨⟨(R u74 Z602 74),(R (R Z6846 u98 98) u119 119),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1580 91),Z7642,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z3124 57),Z5656⟩,⟨⟨(R Z801 u8 8),Z6978,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u44 Z2177 44),(R (R Z7735 u98 98) u99 99),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3471,Z6238⟩,⟨⟨Z1034,Z7340,Z1034,Z1034⟩,⟨(R u121 Z2529 121),(R Z7849 u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3742,Z6482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6546 u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1145 u85 85),(R Z7376 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2642 u119 119),Z3839⟩,⟨⟨(R u71 Z382 71),(R Z6774 u111 111),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1424 91),Z7506,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2925 57),Z4983⟩,⟨⟨Z673,(R (R Z6876 u111 111) u119 119),Z673,Z673⟩,⟨Z1640,(R Z7666 u104 104),Z1640,Z1640⟩,Z3209,Z5970⟩,⟨⟨Z883,(R (R Z7004 u99 99) u111 111),Z883,Z883⟩,⟨(R Z2355 u38 38),(R (R Z7764 u98 98) u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3563,Z6305⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6607 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1232,(R Z7424 u98 98),Z1232,Z1232⟩,Z2689,(R Z4752 u8 8)⟩,⟨⟨(R u74 Z486 74),(R Z6798 u104 104),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1498 u85 85),(R Z7535 u99 99),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u57 Z2950 57),(R Z5269 u36 36)⟩,⟨⟨(R u74 Z704 74),Z6931,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7688 u98 98) u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z3312 u120 120),Z6042⟩,⟨⟨Z936,(R (R Z7029 u111 111) u119 119),Z936,Z936⟩,⟨(R u44 Z2436 44),(R (R Z7792 u99 99) u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3620,(R Z6341 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6666 u119 119),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7447 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2801 u117 117) u120 120),(R (R Z4801 u8 8) u22 22)⟩,⟨⟨(R u91 Z548 91),(R Z6831 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1542,(R Z7562 u119 119),Z1542,Z1542⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z5468 u22 22) u36 36)⟩,⟨⟨Z728,Z6953,Z728,Z728⟩,⟨(R u57 Z2083 57),(R Z7711 u104 104),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3375,Z6086⟩,⟨⟨Z1016,Z7308,Z1016,Z1016⟩,⟨(R u44 Z2452 44),(R (R Z7815 u104 104) u119 119),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3668,Z6449⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z6722 u99 99),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1384 91),(R (R Z7466 u104 104) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u56 Z2866 56),(R Z4842 u8 8)⟩,⟨⟨(R Z616 u108 108),(R (R Z6851 u99 99) u111 111),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1590 91),(R (R Z7647 u98 98) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3158,Z5737⟩,⟨⟨Z809,(R Z6982 u98 98),Z809,Z809⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z7739 u98 98) u99 99) u119 119),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3491,(R Z6254 u98 98)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7345 u104 104),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,Z2560,Z3749,(R Z6494 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6558 u98 98),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1161 21),Z7392,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u56 Z2648 56),Z3864⟩,⟨⟨Z390,Z6781,Z390,Z390⟩,⟨(R u91 Z1429 91),(R Z7514 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2932 121),(R Z5096 u22 22)⟩,⟨⟨Z680,(R Z6881 u119 119),Z680,Z680⟩,⟨Z1648,(R Z7676 u119 119),Z1648,Z1648⟩,(R (R Z3262 u111 111) u119 119),(R Z5990 u98 98)⟩,⟨⟨(R Z908 u22 22),(R Z7008 u99 99),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R (R Z7771 u99 99) u104 104) u111 111),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3574,(R Z6314 u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6612 u104 104) u111 111),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1250 u120 120),(R Z7429 u111 111),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R Z2698 u120 120),(R Z4757 u8 8)⟩,⟨⟨(R u74 Z496 74),Z6803,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1504,(R (R Z7541 u104 104) u111 111),Z1504,Z1504⟩,(R u121 Z2973 121),(R Z5376 u36 36)⟩,⟨⟨(R u74 Z708 74),(R Z6936 u98 98),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z7694 u98 98),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z3319,Z6058⟩,⟨⟨(R u91 Z977 91),Z7033,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2440 44),(R (R Z7803 u104 104) u111 111),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3637,(R Z6362 u98 98)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6702 u119 119),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u74 Z1347 74),(R (R Z7451 u98 98) u119 119),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u56 Z2807 56),(R (R Z4807 u8 8) u22 22)⟩,⟨⟨Z560,(R Z6837 u119 119),Z560,Z560⟩,⟨Z1548,(R Z7566 u119 119),Z1548,Z1548⟩,Z3096,(R Z5481 u22 22)⟩,⟨⟨(R u71 Z761 71),(R Z6957 u119 119),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z2117,Z7722,Z2117,Z2117⟩,Z3403,(R Z6093 u119 119)⟩,⟨⟨Z1025,Z7317,Z1025,Z1025⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z7836 u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3691,(R Z6458 u99 99)⟩⟩,⟨⟨⟨Z287,Z6727,Z287,Z287⟩,⟨(R u91 Z1389 91),(R Z7477 u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u56 Z2870 56),(R Z4853 u8 8)⟩,⟨⟨Z637,(R (R Z6858 u104 104) u111 111),Z637,Z637⟩,⟨(R u91 Z1598 91),(R Z7651 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3179,(R Z5773 u36 36)⟩,⟨⟨Z823,(R Z6990 u119 119),Z823,Z823⟩,⟨(R u44 Z2229 44),(R (R Z7744 u98 98) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3510,(R Z6264 u104 104)⟩,⟨⟨Z1132,(R Z7356 u98 98),Z1132,Z1132⟩,Z2580,Z3754,Z6509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6566 u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),(R Z7402 u99 99),(R u71 Z1182 71),(R u71 Z1182 71)⟩,Z2656,Z3875⟩,⟨⟨(R Z405 u104 104),(R Z6785 u104 104),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u21 Z1455 21),(R (R Z7522 u98 98) u99 99),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2936 121),(R Z5128 u36 36)⟩,⟨⟨Z687,Z6920,Z687,Z687⟩,⟨Z1654,(R (R Z7680 u111 111) u119 119),Z1654,Z1654⟩,(R u56 Z3272 56),Z6014⟩,⟨⟨Z925,(R Z7013 u104 104),Z925,Z925⟩,⟨Z2394,(R (R Z7775 u99 99) u104 104),Z2394,Z2394⟩,Z3598,(R Z6320 u104 104)⟩⟩,⟨⟨⟨Z88,(R Z6620 u104 104),Z88,Z88⟩,⟨Z1254,(R Z7434 u98 98),Z1254,Z1254⟩,(R u37 Z2712 37),(R (R Z4774 u8 8) u36 36)⟩,⟨⟨(R u74 Z507 74),(R Z6821 u104 104),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1513,(R Z7545 u104 104),Z1513,Z1513⟩,(R u121 Z2977 121),(R Z5436 u22 22)⟩,⟨⟨Z712,(R Z6941 u111 111),Z712,Z712⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z7699 u99 99),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z3341,(R Z6068 u99 99)⟩,⟨⟨Z995,Z7293,Z995,Z995⟩,⟨Z2444,(R Z7807 u104 104),Z2444,Z2444⟩,Z3644,(R Z6372 u104 104)⟩⟩,⟨⟨⟨Z172,(R Z6710 u119 119),Z172,Z172⟩,⟨(R u27 Z1368 27),(R Z7457 u99 99),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u56 Z2815 56),(R Z4818 u8 8)⟩,⟨⟨(R u44 Z583 44),(R Z6842 u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1552,Z7637,Z1552,Z1552⟩,(R Z3102 u108 108),(R Z5546 u36 36)⟩,⟨⟨Z778,(R Z6973 u99 99),Z778,Z778⟩,⟨(R u74 Z2150 74),(R Z7726 u111 111),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3447,Z6098⟩,⟨⟨Z1029,(R Z7335 u104 104),Z1029,Z1029⟩,⟨(R u57 Z2490 57),(R Z7843 u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3725,Z6470⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6764,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u91 Z1393 91),(R Z7482 u111 111),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u56 Z2874 56),(R (R Z4865 u8 8) u36 36)⟩,⟨⟨(R Z643 u5 5),(R Z6862 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1620,(R Z7657 u99 99),Z1620,Z1620⟩,Z3193,(R Z5782 u36 36)⟩,⟨⟨Z829,(R Z6995 u98 98),Z829,Z829⟩,⟨(R u37 Z2278 37),(R (R Z7754 u98 98) u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3521,Z6282⟩,⟨⟨Z1136,(R (R Z7362 u99 99) u104 104),Z1136,Z1136⟩,(R Z2591 u98 98),Z3780,(R Z6525 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6534 u98 98) u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1141,(R Z7373 u104 104),Z1141,Z1141⟩,Z2606,Z3830⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z6770 u99 99),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1402 27),Z7501,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u56 Z2879 56),(R Z4888 u8 8)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6873,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1628,(R Z7663 u104 104),Z1628,Z1628⟩,Z3201,Z5943⟩,⟨⟨(R u65 Z866 65),(R Z7000 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z2350 u38 38),(R (R Z7760 u98 98) u111 111),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3539,Z6296⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6590 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1219 56),Z7408,(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2676,Z4671⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6792,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1483,(R (R Z7529 u98 98) u119 119),Z1483,Z1483⟩,(R u121 Z2943 121),(R Z5150 u36 36)⟩,⟨⟨Z701,Z6928,Z701,Z701⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7685 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3303,Z6026⟩,⟨⟨Z933,(R Z7025 u119 119),Z933,Z933⟩,⟨(R Z2406 u39 39),(R (R Z7788 u99 99) u111 111),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3614,Z6336⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7443,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2778 u22 22) u38 38),(R Z4788 u8 8)⟩,⟨⟨(R u27 Z522 27),(R Z6827 u119 119),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1537,(R Z7558 u111 111),Z1537,Z1537⟩,(R u57 (R u27 Z3014 27) 57),(R Z5457 u22 22)⟩,⟨⟨Z717,(R Z6949 u98 98),Z717,Z717⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R Z7708 u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,Z3359,Z6078⟩,⟨⟨Z1006,Z7303,Z1006,Z1006⟩,⟨Z2449,(R Z7812 u104 104),Z2449,Z2449⟩,Z3663,Z6390⟩⟩,⟨⟨⟨Z190,Z6719,Z190,Z190⟩,⟨(R u91 Z1381 91),(R (R Z7463 u104 104) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u56 Z2863 56),(R Z4831 u8 8)⟩,⟨⟨(R u74 Z603 74),(R Z6847 u98 98),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1584 91),(R (R Z7643 u98 98) u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z3132 121),Z5691⟩,⟨⟨(R Z802 u8 8),Z6979,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z7736 u98 98) u99 99) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3472,Z6245⟩,⟨⟨Z1035,(R Z7341 u119 119),Z1035,Z1035⟩,⟨Z2541,(R Z7851 u119 119),Z2541,Z2541⟩,Z3743,(R Z6486 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6550 u98 98) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1146 u85 85),(R Z7383 u111 111),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R (R Z2645 u99 99) u119 119),Z3841⟩,⟨⟨(R u71 Z384 71),Z6776,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u91 Z1425 91),(R Z7507 u111 111),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2929 57),Z5076⟩,⟨⟨Z674,Z6878,Z674,Z674⟩,⟨Z1643,(R Z7673 u111 111),Z1643,Z1643⟩,Z3219,Z5974⟩,⟨⟨Z898,(R Z7005 u99 99),Z898,Z898⟩,⟨Z2367,(R (R Z7766 u98 98) u119 119),Z2367,Z2367⟩,Z3564,Z6308⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6608 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,(R Z7425 u99 99),Z1238,Z1238⟩,(R Z2694 u120 120),(R (R Z4753 u8 8) u22 22)⟩,⟨⟨(R u74 Z489 74),Z6800,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1500,(R (R Z7537 u99 99) u119 119),Z1500,Z1500⟩,(R u57 Z2953 57),(R Z5315 u22 22)⟩,⟨⟨Z705,Z6932,Z705,Z705⟩,⟨(R Z1737 u38 38),(R (R Z7689 u98 98) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3314 u120 120),Z6044⟩,⟨⟨(R u27 Z945 27),(R Z7030 u111 111),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2437,(R Z7793 u99 99),Z2437,Z2437⟩,Z3632,(R Z6342 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6668 u119 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1307,(R (R Z7448 u98 98) u111 111),Z1307,Z1307⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z4802 u8 8) u22 22)⟩,⟨⟨(R u91 Z554 91),Z6833,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1544,Z7563,Z1544,Z1544⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z5470 u22 22) u36 36)⟩,⟨⟨(R u71 Z752 71),(R Z6954 u111 111),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u121 Z2093 121),(R Z7718 u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3376,Z6088⟩,⟨⟨Z1018,(R Z7310 u98 98),Z1018,Z1018⟩,⟨(R u44 Z2453 44),(R (R Z7817 u104 104) u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3670,Z6450⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6723 u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1385 91),(R Z7467 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u56 Z2867 56),(R Z4847 u8 8)⟩,⟨⟨Z618,(R Z6853 u99 99),Z618,Z618⟩,⟨(R u91 Z1591 91),(R Z7648 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3173,(R Z5763 u36 36)⟩,⟨⟨Z815,(R Z6984 u104 104),Z815,Z815⟩,⟨(R u44 Z2224 44),(R (R Z7740 u98 98) u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3495,(R Z6258 u99 99)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z7350,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2561,Z3750,(R Z6498 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6560 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1163 21),(R Z7395 u119 119),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2649,Z3866⟩,⟨⟨Z391,Z6782,Z391,Z391⟩,⟨(R u91 Z1430 91),(R Z7517 u111 111),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2933 121),Z5104⟩,⟨⟨Z681,Z6882,Z681,Z681⟩,⟨Z1649,Z7677,Z1649,Z1649⟩,(R (R Z3263 u111 111) u119 119),(R Z5994 u99 99)⟩,⟨⟨Z913,(R Z7010 u104 104),Z913,Z913⟩,⟨(R Z2378 u109 109),(R (R Z7772 u99 99) u104 104),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3575,(R Z6317 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z6614 u104 104),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1251 u120 120),Z7431,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R Z2699 u120 120),(R (R Z4758 u8 8) u36 36)⟩,⟨⟨(R u74 Z498 74),(R Z6804 u119 119),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1506,(R Z7542 u104 104),Z1506,Z1506⟩,(R u121 Z2974 121),(R Z5377 u36 36)⟩,⟨⟨(R u74 Z709 74),(R Z6937 u99 99),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R (R Z7695 u98 98) u119 119),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108)⟩,Z3322,(R Z6062 u98 98)⟩,⟨⟨(R u91 Z980 91),(R Z7034 u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2441 44),(R Z7804 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3639,(R Z6364 u98 98)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6704 u119 119),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u74 Z1350 74),(R (R Z7453 u99 99) u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u56 Z2808 56),(R (R Z4812 u8 8) u22 22)⟩,⟨⟨Z565,Z6838,Z565,Z565⟩,⟨Z1549,(R Z7633 u98 98),Z1549,Z1549⟩,(R Z3099 u108 108),(R Z5489 u22 22)⟩,⟨⟨(R u71 Z764 71),Z6958,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u44 Z2119 44),(R Z7723 u111 111),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3441,(R Z6094 u119 119)⟩,⟨⟨Z1026,(R Z7318 u119 119),Z1026,Z1026⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),Z7837,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3692,(R Z6462 u104 104)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6728,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1390 91),(R Z7479 u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u56 Z2871 56),(R Z4857 u8 8)⟩,⟨⟨(R Z639 u5 5),(R Z6859 u104 104),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1606,(R (R Z7652 u99 99) u104 104),Z1606,Z1606⟩,Z3184,(R Z5774 u36 36)⟩,⟨⟨Z824,Z6991,Z824,Z824⟩,⟨(R u44 Z2230 44),(R (R Z7745 u98 98) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3515,Z6269⟩,⟨⟨Z1133,(R (R Z7357 u98 98) u111 111),Z1133,Z1133⟩,Z2585,Z3756,Z6510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6570 u99 99) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z7403 u104 104),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u56 Z2658 56),Z3879⟩,⟨⟨Z406,Z6787,Z406,Z406⟩,⟨(R u21 Z1456 21),(R (R Z7523 u98 98) u104 104),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u121 Z2937 121),Z5131⟩,⟨⟨Z691,(R Z6922 u98 98),Z691,Z691⟩,⟨Z1655,(R Z7681 u111 111),Z1655,Z1655⟩,(R u56 Z3273 56),Z6016⟩,⟨⟨Z927,(R (R Z7014 u104 104) u119 119),Z927,Z927⟩,⟨Z2395,(R (R Z7782 u99 99) u111 111),Z2395,Z2395⟩,Z3599,Z6325⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6621 u104 104) u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7436 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2714 37),(R Z4776 u8 8)⟩,⟨⟨(R u74 Z508 74),Z6823,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1519,Z7553,Z1519,Z1519⟩,(R u121 Z2979 121),(R Z5443 u22 22)⟩,⟨⟨Z713,Z6942,Z713,Z713⟩,⟨(R u37 Z1882 37),(R (R Z7700 u99 99) u111 111),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3351,(R Z6069 u104 104)⟩,⟨⟨Z1001,Z7295,Z1001,Z1001⟩,⟨Z2445,(R (R Z7808 u104 104) u111 111),Z2445,Z2445⟩,Z3645,Z6378⟩⟩,⟨⟨⟨Z174,(R Z6712 u119 119),Z174,Z174⟩,⟨(R u27 Z1377 27),(R Z7458 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2824,(R Z4825 u8 8)⟩,⟨⟨(R u74 Z592 74),(R (R Z6843 u98 98) u111 111),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1554 27),(R Z7638 u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z3103 u108 108),Z5591⟩,⟨⟨(R Z798 u8 8),(R Z6974 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u74 Z2162 74),Z7727,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3449,Z6234⟩,⟨⟨Z1031,Z7337,Z1031,Z1031⟩,⟨(R u57 Z2493 57),(R (R Z7844 u111 111) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3726,(R Z6473 u111 111)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6765,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1395 27),Z7483,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u56 Z2875 56),(R Z4876 u8 8)⟩,⟨⟨Z645,(R Z6869 u111 111),Z645,Z645⟩,⟨Z1621,(R (R Z7658 u99 99) u119 119),Z1621,Z1621⟩,Z3195,Z5789⟩,⟨⟨Z830,(R (R Z6996 u98 98) u111 111),Z830,Z830⟩,⟨(R u37 Z2285 37),(R Z7755 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3522,(R Z6285 u119 119)⟩,⟨⟨Z1137,(R Z7364 u99 99),Z1137,Z1137⟩,(R Z2592 u98 98),Z3784,(R Z6526 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6538 u98 98) u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1142 u85 85),(R Z7374 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2616,Z3832⟩,⟨⟨(R u71 Z380 71),(R Z6771 u104 104),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1421 91),(R Z7502 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u56 Z2881 56),(R Z4897 u8 8)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6874 u111 111),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1631,(R Z7664 u104 104),Z1631,Z1631⟩,Z3202,Z5954⟩,⟨⟨(R u65 Z872 65),(R (R Z7001 u99 99) u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z2351 u38 38),(R (R (R Z7761 u98 98) u111 111) u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3545,Z6301⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6605 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z7409 u119 119),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2687,(R Z4735 u8 8)⟩,⟨⟨(R u65 Z443 65),Z6794,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1494 u85 85),(R (R Z7531 u99 99) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2944 121),Z5177⟩,⟨⟨(R u74 Z702 74),Z6929,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7686,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z3306,Z6038⟩,⟨⟨Z934,(R Z7027 u111 111),Z934,Z934⟩,⟨(R Z2407 u39 39),(R (R (R Z7789 u99 99) u111 111) u119 119),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3615,Z6338⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6662,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7444 u98 98) u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2797,(R (R Z4789 u8 8) u36 36)⟩,⟨⟨(R u27 Z528 27),Z6828,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1539,(R (R Z7559 u111 111) u119 119),Z1539,Z1539⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z5464 u22 22) u36 36)⟩,⟨⟨Z724,(R Z6950 u99 99),Z724,Z724⟩,⟨(R u57 Z2067 57),(R Z7709 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3372,(R Z6082 u111 111)⟩,⟨⟨Z1011,Z7304,Z1011,Z1011⟩,⟨Z2450,(R (R Z7813 u104 104) u119 119),Z2450,Z2450⟩,Z3665,(R Z6393 u119 119)⟩⟩,⟨⟨⟨Z247,Z6720,Z247,Z247⟩,⟨(R u91 Z1382 91),(R Z7464 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u56 Z2864 56),(R Z4838 u8 8)⟩,⟨⟨(R u74 Z605 74),(R (R Z6848 u99 99) u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1585 91),(R (R Z7644 u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z3138 121),Z5725⟩,⟨⟨(R Z803 u8 8),(R Z6980 u119 119),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z7737 u98 98) u99 99),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3475,Z6246⟩,⟨⟨Z1036,Z7342,Z1036,Z1036⟩,Z2553,Z3745,Z6490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6552 u98 98) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R Z7386 u119 119),Z1148,Z1148⟩,(R (R Z2646 u99 99) u119 119),Z3854⟩,⟨⟨(R u71 Z385 71),(R Z6777 u119 119),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1426 91),Z7509,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2930 121),(R (R Z5092 u22 22) u36 36)⟩,⟨⟨Z675,(R Z6879 u119 119),Z675,Z675⟩,⟨Z1646,Z7674,Z1646,Z1646⟩,(R (R Z3258 u111 111) u119 119),Z5982⟩,⟨⟨(R Z904 u22 22),(R Z7006 u99 99),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2371,(R (R Z7768 u98 98) u119 119),Z2371,Z2371⟩,Z3570,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6610 u104 104) u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1239,(R Z7426 u104 104),Z1239,Z1239⟩,(R Z2695 u120 120),(R Z4755 u8 8)⟩,⟨⟨(R u74 Z491 74),(R Z6801 u111 111),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1501,(R Z7538 u99 99),Z1501,Z1501⟩,(R u57 Z2954 57),(R Z5316 u22 22)⟩,⟨⟨Z706,Z6934,Z706,Z706⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z7691 u98 98),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,(R Z3316 u120 120),Z6046⟩,⟨⟨(R u91 Z971 91),Z7031,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2438,(R (R Z7794 u99 99) u119 119),Z2438,Z2438⟩,Z3633,(R Z6344 u119 119)⟩⟩,⟨⟨⟨Z141,(R (R Z6681 u111 111) u119 119),Z141,Z141⟩,⟨(R Z1330 u10 10),(R Z7449 u98 98),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z4803 u8 8) u22 22) u36 36)⟩,⟨⟨(R u91 Z555 91),(R Z6834 u111 111),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1546,(R Z7564 u119 119),Z1546,Z1546⟩,(R u44 Z3069 44),(R (R Z5472 u22 22) u36 36)⟩,⟨⟨(R u71 Z755 71),Z6955,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u121 Z2106 121),Z7720,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3378,Z6090⟩,⟨⟨Z1021,(R Z7312 u104 104),Z1021,Z1021⟩,⟨Z2455,(R Z7834 u111 111),Z2455,Z2455⟩,Z3689,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z6725,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R Z7474 u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u56 Z2868 56),(R (R Z4849 u8 8) u36 36)⟩,⟨⟨Z619,(R (R Z6854 u99 99) u119 119),Z619,Z619⟩,⟨(R u91 Z1592 91),(R Z7649 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3174,(R Z5765 u36 36)⟩,⟨⟨Z821,(R Z6987 u111 111),Z821,Z821⟩,⟨(R u44 Z2226 44),(R (R Z7742 u98 98) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3508,(R Z6261 u104 104)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7352,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2563,Z3752,(R Z6502 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6562 u98 98) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u7 7),Z7399,(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z2651,Z3868⟩,⟨⟨Z393,(R Z6783 u98 98),Z393,Z393⟩,⟨Z1447,Z7518,Z1447,Z1447⟩,(R u121 Z2934 121),Z5120⟩,⟨⟨Z685,(R Z6883 u119 119),Z685,Z685⟩,⟨Z1652,(R Z7678 u111 111),Z1652,Z1652⟩,Z3264,(R Z5998 u104 104)⟩,⟨⟨Z914,(R (R Z7011 u104 104) u111 111),Z914,Z914⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7773 u99 99) u104 104),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3579,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6616 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1252 u120 120),(R Z7432 u119 119),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u37 Z2703 37),(R Z4760 u8 8)⟩,⟨⟨(R u74 Z500 74),Z6818,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1507,(R Z7543 u104 104),Z1507,Z1507⟩,(R u121 Z2975 121),(R Z5379 u36 36)⟩,⟨⟨(R u74 Z710 74),(R Z6938 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R Z7696 u98 98),(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108)⟩,Z3326,(R Z6064 u98 98)⟩,⟨⟨Z985,Z7035,Z985,Z985⟩,⟨(R u44 Z2442 44),(R Z7805 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3641,(R Z6366 u99 99)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6706,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1355,(R Z7455 u99 99),Z1355,Z1355⟩,(R u56 Z2811 56),(R Z4815 u8 8)⟩,⟨⟨Z570,(R (R Z6839 u98 98) u99 99),Z570,Z570⟩,⟨Z1550,(R Z7634 u99 99),Z1550,Z1550⟩,Z3100,(R Z5493 u22 22)⟩,⟨⟨(R Z773 u111 111),Z6971,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u44 Z2128 44),(R Z7724 u111 111),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3443,(R Z6095 u119 119)⟩,⟨⟨Z1027,(R Z7333 u98 98),Z1027,Z1027⟩,⟨(R (R Z2485 u104 104) u111 111),(R Z7838 u119 119),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3694,(R Z6464 u104 104)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6729 u119 119),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z1391 91),(R Z7480 u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u56 Z2872 56),(R (R Z4860 u8 8) u36 36)⟩,⟨⟨(R Z640 u5 5),(R Z6860 u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1609,(R Z7654 u99 99),Z1609,Z1609⟩,Z3186,(R Z5776 u36 36)⟩,⟨⟨Z825,(R (R Z6992 u98 98) u99 99),Z825,Z825⟩,⟨(R u44 Z2236 44),(R (R (R Z7746 u98 98) u104 104) u119 119),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3517,Z6270⟩,⟨⟨Z1134,(R Z7359 u98 98),Z1134,Z1134⟩,(R Z2588 u98 98),Z3775,Z6518⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6578 u99 99),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1201,Z7405,Z1201,Z1201⟩,(R u56 Z2660 56),Z3881⟩,⟨⟨(R Z429 u10 10),(R Z6788 u111 111),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u21 Z1461 21),(R (R Z7526 u98 98) u111 111),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u121 Z2938 121),(R Z5138 u36 36)⟩,⟨⟨(R u74 Z698 74),(R Z6923 u99 99),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1656,Z7682,Z1656,Z1656⟩,(R u56 Z3279 56),Z6018⟩,⟨⟨Z930,(R Z7015 u104 104),Z930,Z930⟩,⟨Z2401,(R Z7783 u99 99),Z2401,Z2401⟩,Z3602,Z6326⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6622 u104 104) u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7439 u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 (R u21 Z2716 21) 37),(R (R Z4784 u8 8) u22 22)⟩,⟨⟨(R u74 Z509 74),(R Z6824 u111 111),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1521 u22 22),Z7554,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u121 Z2980 121),(R Z5447 u22 22)⟩,⟨⟨(R u74 Z714 74),Z6943,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u37 Z1883 37),(R Z7704 u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3352,(R Z6070 u104 104)⟩,⟨⟨Z1002,(R Z7297 u98 98),Z1002,Z1002⟩,⟨(R u44 Z2446 44),(R (R Z7809 u104 104) u111 111),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3647,Z6385⟩⟩,⟨⟨⟨Z180,Z6715,Z180,Z180⟩,⟨(R u91 Z1378 91),(R (R Z7459 u99 99) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u56 Z2860 56),(R Z4826 u8 8)⟩,⟨⟨(R u74 Z593 74),(R Z6844 u98 98),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1559 27),Z7639,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u57 Z3112 57),Z5601⟩,⟨⟨(R Z799 u8 8),Z6976,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7730 u119 119),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3469,Z6236⟩,⟨⟨Z1032,(R Z7338 u111 111),Z1032,Z1032⟩,⟨(R u121 Z2516 121),(R (R Z7846 u111 111) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3727,(R Z6474 u111 111)⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z6767,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,⟨(R u27 Z1396 27),(R Z7484 u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u56 Z2876 56),(R Z4878 u8 8)⟩,⟨⟨(R Z665 u69 69),Z6870,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1622,(R Z7659 u99 99),Z1622,Z1622⟩,Z3198,Z5818⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6997 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z2291 37),(R Z7756 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3524,(R Z6286 u119 119)⟩,⟨⟨Z1138,(R Z7369 u99 99),Z1138,Z1138⟩,(R Z2593 u98 98),Z3813,(R Z6528 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23329 ok23329)
